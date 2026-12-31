import Mathlib

namespace EndpointLayers

def order (m q a b z : ℕ) : ℕ := m + q + a + b + z + 2

def middle (a b z : ℕ) : ℕ := a + b + z

def leftFactor (m a b z : ℕ) : ℕ := m * (b + 1) + middle a b z + 1

def rightFactor (q a b z : ℕ) : ℕ := q * (a + 1) + middle a b z + 1

def numerator (m q a b z : ℕ) : ℕ :=
  (order m q a b z - 1) *
    (leftFactor m a b z * rightFactor q a b z + middle a b z + 1)

def denominator (m q a b z : ℕ) : ℕ :=
  order m q a b z * leftFactor m a b z * rightFactor q a b z

def sharpParameters (m q a b z : ℕ) : Prop :=
  m = 2 ∧ q = 2 ∧ a = 1 ∧ b = 1 ∧ z = 0

instance (m q a b z : ℕ) : Decidable (sharpParameters m q a b z) :=
  inferInstanceAs (Decidable (m = 2 ∧ q = 2 ∧ a = 1 ∧ b = 1 ∧ z = 0))

theorem strictLarge (m q a b z : ℕ) (large : 14 ≤ order m q a b z) :
    13 * denominator m q a b z < 14 * numerator m q a b z := by
  unfold numerator denominator
  set n := order m q a b z
  set x := leftFactor m a b z
  set y := rightFactor q a b z
  set s := middle a b z
  have scale : 13 * n ≤ 14 * (n - 1) := by omega
  have base := Nat.mul_le_mul_right (x * y) scale
  calc
    13 * (n * x * y) = (13 * n) * (x * y) := by ring
    _ ≤ (14 * (n - 1)) * (x * y) := base
    _ < (14 * (n - 1)) * (x * y + s + 1) := by
      apply Nat.mul_lt_mul_of_pos_left
      · omega
      · omega
    _ = 14 * ((n - 1) * (x * y + s + 1)) := by ring

private theorem boundedCheck :
    ∀ (a : Fin 12) (b : Fin (12 - a.val)) (m : Fin (12 - a.val - b.val))
      (q : Fin (12 - a.val - b.val - m.val))
      (z : Fin (12 - a.val - b.val - m.val - q.val)),
      13 * denominator m q (a.val + 1) (b.val + 1) z ≤
        14 * numerator m q (a.val + 1) (b.val + 1) z ∧
      (13 * denominator m q (a.val + 1) (b.val + 1) z =
        14 * numerator m q (a.val + 1) (b.val + 1) z ↔
        sharpParameters m q (a.val + 1) (b.val + 1) z) := by
  decide +kernel

theorem sharp (m q a b z : ℕ) (ha : 0 < a) (hb : 0 < b) :
    13 * denominator m q a b z ≤ 14 * numerator m q a b z ∧
    (13 * denominator m q a b z = 14 * numerator m q a b z ↔
      sharpParameters m q a b z) := by
  by_cases small : order m q a b z < 14
  · have bounds := small
    unfold order at bounds
    have aiLt : a - 1 < 12 := by omega
    have biLt : b - 1 < 12 - (a - 1) := by omega
    have mLt : m < 12 - (a - 1) - (b - 1) := by omega
    have qLt : q < 12 - (a - 1) - (b - 1) - m := by omega
    have zLt : z < 12 - (a - 1) - (b - 1) - m - q := by omega
    have checked := boundedCheck ⟨a - 1, aiLt⟩ ⟨b - 1, biLt⟩
      ⟨m, mLt⟩ ⟨q, qLt⟩ ⟨z, zLt⟩
    simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using checked
  · have strict := strictLarge m q a b z (by omega)
    refine ⟨strict.le, ⟨fun equality => (strict.ne equality).elim, ?_⟩⟩
    rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

#print axioms sharp

theorem separatedBound {n A B : ℝ} (hn : 2 ≤ n) (hA : 0 < A) (hB : 0 < B)
    (hsLower : n ≤ A+B) (hsUpper : A+B ≤ 2*n-2) :
    25 / 27 ≤ (n-1)/n * (1 + (A+B-n+1)/(A*B)) := by
  let s := A + B
  have hnp : 0 < n := by linarith
  have hnp1 : 0 < n-1 := by linarith
  have hsp : 0 < s := by dsimp [s]; positivity
  have hsl : n ≤ s := hsLower
  have hsu : s ≤ 2*n-2 := hsUpper
  have hAB : 0 < A*B := mul_pos hA hB
  have hsShift : 0 ≤ s-n+1 := by linarith
  have hAMGM : 4*(A*B) ≤ s^2 := by dsimp [s]; nlinarith [sq_nonneg (A-B)]
  have hraw₁ : 4/(s^2) ≤ 1/(A*B) := by
    apply (div_le_div_iff₀ (by positivity : 0 < s^2) hAB).mpr
    linarith
  have hraw₂ : 4/(n^2) ≤ 4*(s-n+1)/(s^2) := by
    apply (div_le_div_iff₀ (by positivity : 0 < n^2) (by positivity : 0 < s^2)).mpr
    have hfactor : n^2*(s-n+1)-s^2 = (s-n)*(n^2-n-s) := by ring
    have hnonneg : 0 ≤ (s-n)*(n^2-n-s) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ n-1 by linarith) (show 0 ≤ n-2 by linarith)]
    nlinarith
  have hraw₃ : 4*(s-n+1)/(s^2) ≤ (s-n+1)/(A*B) := by
    have h := mul_le_mul_of_nonneg_right hraw₁ hsShift
    calc
      4*(s-n+1)/(s^2) = (4/(s^2))*(s-n+1) := by ring
      _ ≤ (1/(A*B))*(s-n+1) := h
      _ = (s-n+1)/(A*B) := by ring
  have hbase :
      (n-1)/n * (1 + 4/(n^2)) - 25/27 =
        (n-6)^2*(2*n-3)/(27*n^3) := by
    field_simp [hnp.ne']
    ring
  have hbase' : 25/27 ≤ (n-1)/n * (1 + 4/(n^2)) := by
    have hlinear : 0 ≤ 2*n-3 := by linarith
    have hnonneg : 0 ≤ (n-6)^2*(2*n-3)/(27*n^3) := by positivity
    linarith
  exact hbase'.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (hraw₂.trans hraw₃) 1)
    (by positivity))

#print axioms separatedBound

end EndpointLayers
