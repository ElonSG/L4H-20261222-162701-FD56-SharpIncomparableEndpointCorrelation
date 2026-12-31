fn count(pred: &[usize], remaining: usize) -> u64 {
    if remaining == 0 {
        return 1;
    }
    let mut extensions = 0;
    for (i, &predecessors) in pred.iter().enumerate() {
        let bit = 1 << i;
        if remaining & bit != 0 && predecessors & remaining == 0 {
            extensions += count(pred, remaining ^ bit);
        }
    }
    extensions
}

fn four_counts(pred: &[usize], x: usize, y: usize) -> [u64; 4] {
    let whole = (1 << pred.len()) - 1;
    let remove_x = whole ^ (1 << x);
    let remove_y = whole ^ (1 << y);
    let core = remove_x ^ (1 << y);
    [
        count(pred, whole),
        count(pred, core),
        count(pred, remove_x),
        count(pred, remove_y),
    ]
}

fn experiment(m: usize, q: usize, a: usize, b: usize, z: usize) {
    let start_d = m;
    let start_u = m + a;
    let start_z = m + a + b;
    let start_h = m + a + b + z;
    let x = start_h + q;
    let y = x + 1;
    let n = x + 2;
    let mut pred = vec![0; n];
    let left = (1 << m) - 1;
    let middle_and_left = (1 << start_h) - 1;
    for p in &mut pred[start_d..start_h] {
        *p = left;
    }
    for p in &mut pred[start_u..start_z] {
        *p |= 1 << x;
    }
    for p in &mut pred[start_h..x] {
        *p = middle_and_left | (1 << x);
    }
    pred[y] = (1 << start_u) - 1;
    let counts = four_counts(&pred, x, y);
    let s = a + b + z;
    let left_factor = m * (b + 1) + s + 1;
    let right_factor = q * (a + 1) + s + 1;
    let numerator = (n - 1) * (left_factor * right_factor + s + 1);
    let denominator = n * left_factor * right_factor;
    assert_eq!(
        ((n - 1) as u64) * counts[0] * counts[1] * (denominator as u64),
        (n as u64) * counts[2] * counts[3] * (numerator as u64),
    );
    println!(
        "m={m} q={q} a={a} b={b} z={z}; e(P),e(Q),e(P-x),e(P-y)={counts:?}; r={numerator}/{denominator}",
    );
}

fn main() {
    experiment(2, 2, 1, 1, 0);
    experiment(1, 2, 2, 2, 1);
    let neutral_in_both = [0, 0, 0b010011, 0b000011, 0, 1];
    let counts = four_counts(&neutral_in_both, 4, 5);
    assert_eq!(counts, [57, 4, 14, 14]);
    println!("ordinal cut with neutral in both layers, e(P),e(Q),e(P-x),e(P-y)={counts:?}; r=95/98");
}
