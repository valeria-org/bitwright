//! A small feasibility heuristic shared by arithmetic and floating point.
//! No result here constitutes either a model or a proof. Callers check
//! proposed assignments or weights independently with exact arithmetic.

pub(crate) enum Guess {
    Point(Vec<f64>),
    Weights(Vec<(usize, f64)>),
}

/// A short floating-point feasibility search with all nonbasic values
/// at zero. Original variables are free. Only slack variables must be
/// nonnegative. Index 0 is reserved, and column n stores the constant.
/// The pivot bound is purely a limit on this heuristic.
pub(crate) fn guess<E>(
    mut a: Vec<Vec<f64>>,
    n: usize,
    mut spend: impl FnMut(usize) -> Result<bool, E>,
) -> Result<Option<Guess>, E> {
    let mut basic: Vec<_> = (n..n + a.len()).collect();
    let mut nonbasic: Vec<_> = (0..n).collect();

    let cost = a.len() * (n + 1);
    let mut pivot = Vec::with_capacity(n + 1);
    for _ in 0..(16 * n + 64) {
        if !spend(cost)? {
            return Ok(None);
        }
        let leaving = (0..a.len())
            .filter(|&i| basic[i] >= n && a[i][n] < -1e-8)
            .min_by(|&i, &j| a[i][n].total_cmp(&a[j][n]));
        let Some(i) = leaving else {
            let mut point = vec![0.0; n];
            for (&v, row) in basic.iter().zip(&a) {
                if v < n {
                    point[v] = row[n];
                }
            }
            return Ok(Some(Guess::Point(point)));
        };
        let entering = (1..n)
            .filter(|&j| a[i][j] > 1e-10 || nonbasic[j] < n && a[i][j] < -1e-10)
            .max_by(|&x, &y| {
                (nonbasic[x] < n)
                    .cmp(&(nonbasic[y] < n))
                    .then_with(|| a[i][x].abs().total_cmp(&a[i][y].abs()))
            });
        let Some(j) = entering else {
            // The negative slack on this row is expressed via other
            // slacks. Suggest a nonnegative combination of original rows.
            // Rounding and the stopping tolerance make this only a hint.
            let mut weights = vec![(basic[i] - n, 1.0)];
            for (j, &v) in nonbasic.iter().enumerate() {
                if v >= n && a[i][j] < 0.0 {
                    weights.push((v - n, -a[i][j]));
                }
            }
            return Ok(Some(Guess::Weights(weights)));
        };
        std::mem::swap(&mut basic[i], &mut nonbasic[j]);
        pivot.clone_from(&a[i]);
        let inv = pivot[j].recip();
        for c in &mut pivot {
            *c *= -inv;
        }
        pivot[j] = inv;
        for (k, row) in a.iter_mut().enumerate() {
            let factor = row[j];
            if k != i && factor != 0.0 {
                row[j] = 0.0;
                for (x, &c) in row.iter_mut().zip(&pivot) {
                    *x += factor * c;
                }
            }
        }
        std::mem::swap(&mut pivot, &mut a[i]);
    }
    Ok(None)
}
