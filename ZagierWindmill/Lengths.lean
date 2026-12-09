import ZagierWindmill.Orbits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Fase L: longitudes de los `Φ`-ciclos por la fracción continua ordinaria (Corolario 12(b))

Para una forma simple `Q = [A, B, C]` (`A > 0 > C`) de discriminante `n` no cuadrado, la nota
asocia `α_Q = (B + √n) / (2A)`; `Φ_CZ` (aquí `phiInv`) actúa sobre `α` como `x ↦ x − 1` si
`x ≥ 1` y como `x ↦ x / (1 − x)` si `x < 1`.

Todo en enteros:
* `fval Q x = Q(x, −1) = A x² − B x + C`, cuyas raíces son `α_Q > 0 > α_Q^σ`;
* `shift Q j = Q(X − jY, Y)`, la forma de `α_Q − j`;
* `cfQuot Q = ⌊(B + ⌊√n⌋) / (2A)⌋ = ⌊α_Q⌋` (`cfQuot_eq_floor`), caracterizado por
  `fval Q a < 0 < fval Q (a + 1)` (`cfQuot_spec`, `cfQuot_eq_of`);
* `cfStep Q = ι (shift Q ⌊α_Q⌋)`, la forma de `1 / (α_Q − ⌊α_Q⌋)` (`alpha_cfStep`): el paso de la
  fracción continua ordinaria.

Resultado (`lengths_cf`): si `Q` es un punto periódico de `cfStep` con periodo mínimo `r`, el
periodo mínimo de `phi` en `Q` es `Σ_{j<r} cfQuot (cfStep^j Q)` si `r` es par y el doble si `r`
es impar. `lengths_cf_eventually` y `cfStep_eventually_periodic` dan el caso de una forma simple
cualquiera (fracción continua eventualmente periódica).
-/

namespace WindmillLengths

open WindmillFarey WindmillBridge

/-! ## Definiciones -/

/-- `Q(x, −1) = A x² − B x + C`. -/
def fval (Q : ℤ × ℤ × ℤ) (x : ℤ) : ℤ := Q.1 * x ^ 2 - Q.2.1 * x + Q.2.2

/-- `Q(X − jY, Y)`: la forma de `α_Q − j`. -/
def shift (Q : ℤ × ℤ × ℤ) (j : ℤ) : ℤ × ℤ × ℤ := (Q.1, Q.2.1 - 2 * j * Q.1, fval Q j)

/-- Cociente parcial `⌊α_Q⌋ = ⌊(B + ⌊√n⌋) / (2A)⌋`. -/
def cfQuot (Q : ℤ × ℤ × ℤ) : ℕ :=
  ((Q.2.1 + ((Nat.sqrt (disc Q).toNat : ℕ) : ℤ)) / (2 * Q.1)).toNat

/-- Paso de la fracción continua ordinaria: la forma de `1 / (α_Q − ⌊α_Q⌋)`. -/
def cfStep (Q : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := iota (shift Q (cfQuot Q))

/-- Suma de los `k` primeros cocientes parciales a partir de `Q`. -/
def qsum (Q : ℤ × ℤ × ℤ) (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, cfQuot (cfStep^[j] Q)

/-- `α_Q = (B + √n) / (2A)`. -/
noncomputable def alpha (Q : ℤ × ℤ × ℤ) : ℝ :=
  ((Q.2.1 : ℝ) + Real.sqrt (disc Q : ℝ)) / (2 * (Q.1 : ℝ))

lemma cfStep_eq (Q : ℤ × ℤ × ℤ) : cfStep Q = iota (shift Q (cfQuot Q)) := rfl

lemma iota_cfStep (Q : ℤ × ℤ × ℤ) : iota (cfStep Q) = shift Q (cfQuot Q) := T2_invol _

/-! ## Álgebra de `fval` y `shift` -/

lemma four_fval (Q : ℤ × ℤ × ℤ) (x : ℤ) :
    4 * Q.1 * fval Q x = (2 * Q.1 * x - Q.2.1) ^ 2 - disc Q := by
  simp only [fval, disc]; ring

lemma fval_shift (Q : ℤ × ℤ × ℤ) (j x : ℤ) : fval (shift Q j) x = fval Q (x + j) := by
  simp only [fval, shift]; ring

lemma disc_shift (Q : ℤ × ℤ × ℤ) (j : ℤ) : disc (shift Q j) = disc Q := by
  simp only [disc, shift, fval]; ring

lemma shift_zero (Q : ℤ × ℤ × ℤ) : shift Q 0 = Q := by
  obtain ⟨A, B, C⟩ := Q
  simp [shift, fval]

lemma fval_iota_one (Q : ℤ × ℤ × ℤ) : fval (iota Q) 1 = - fval Q 1 := by
  simp only [fval, iota]; ring

lemma fval_iota_neg_one (Q : ℤ × ℤ × ℤ) : fval (iota Q) (-1) = - fval Q (-1) := by
  simp only [fval, iota]; ring

lemma cfStep_disc (Q : ℤ × ℤ × ℤ) : disc (cfStep Q) = disc Q := by
  rw [cfStep_eq, T2_disc, disc_shift]

/-- Convexidad: `fval Q < 0` en `[0, a]` si `fval Q a < 0` (pues `fval Q 0 = C < 0`). -/
lemma fval_neg_of_le (Q : ℤ × ℤ × ℤ) (hs : simple Q) {a x : ℤ} (hx0 : 0 ≤ x) (hxa : x ≤ a)
    (ha : fval Q a < 0) : fval Q x < 0 := by
  obtain ⟨hA, hC⟩ := hs
  rcases eq_or_lt_of_le hx0 with h | h
  · subst h
    simp only [fval]
    linarith
  · have key : a * fval Q x = (a - x) * Q.2.2 + x * fval Q a + Q.1 * a * x * (x - a) := by
      simp only [fval]; ring
    have ha0 : 0 < a := lt_of_lt_of_le h hxa
    have t1 : (a - x) * Q.2.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hC.le
    have t2 : x * fval Q a < 0 := mul_neg_of_pos_of_neg h ha
    have t3 : Q.1 * a * x * (x - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hA.le ha0.le) h.le) (by linarith)
    have t4 : a * fval Q x < 0 := by rw [key]; linarith
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonneg ha0.le hc
    linarith

/-! ## El cociente parcial -/

/-- `cfQuot Q` es el entero `a ≥ 0` con `fval Q a < 0 < fval Q (a + 1)`. -/
theorem cfQuot_spec {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) :
    fval Q (cfQuot Q) < 0 ∧ 0 < fval Q ((cfQuot Q : ℤ) + 1) := by
  obtain ⟨hA, hC⟩ := hs
  have hdisc : disc Q = Q.2.1 ^ 2 - 4 * Q.1 * Q.2.2 := rfl
  have hBn : Q.2.1 ^ 2 < n := by
    rw [← hd, hdisc]; nlinarith
  have hnpos : 0 < n := by nlinarith [sq_nonneg Q.2.1]
  have hntn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hnpos.le
  obtain ⟨s, hs_def⟩ : ∃ s : ℤ, s = ((Nat.sqrt n.toNat : ℕ) : ℤ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs_def]; exact Int.natCast_nonneg _
  have hs1 : s ^ 2 ≤ n := by
    have h := Nat.sqrt_le' n.toNat
    have h2 : (((Nat.sqrt n.toNat) ^ 2 : ℕ) : ℤ) ≤ ((n.toNat : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h2
    rw [hntn] at h2
    rw [hs_def]; exact h2
  have hs2 : n < (s + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' n.toNat
    have h2 : ((n.toNat : ℕ) : ℤ) < (((Nat.sqrt n.toNat).succ ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h2
    rw [hntn] at h2
    rw [hs_def]; exact h2
  have hs3 : s ^ 2 < n := lt_of_le_of_ne hs1 (hn s)
  have hBs : 0 ≤ Q.2.1 + s := by
    by_contra hc
    rw [not_le] at hc
    have h1 : (s + 1) ^ 2 ≤ Q.2.1 ^ 2 := by nlinarith
    linarith
  have hA2 : 0 < 2 * Q.1 := by linarith
  obtain ⟨q, hq_def⟩ : ∃ q : ℤ, q = (Q.2.1 + s) / (2 * Q.1) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq_def]; exact Int.ediv_nonneg hBs hA2.le
  have hcq : (cfQuot Q : ℤ) = q := by
    unfold cfQuot
    rw [hd, ← hs_def, ← hq_def]
    exact Int.toNat_of_nonneg hq0
  have hdm := Int.mul_ediv_add_emod (Q.2.1 + s) (2 * Q.1)
  have hr0 := Int.emod_nonneg (Q.2.1 + s) hA2.ne'
  have hr1 := Int.emod_lt_of_pos (Q.2.1 + s) hA2
  rw [← hq_def] at hdm
  have hlo : 2 * Q.1 * q ≤ Q.2.1 + s := by linarith
  have hhi : Q.2.1 + s < 2 * Q.1 * q + 2 * Q.1 := by linarith
  rw [hcq]
  constructor
  · have hsq : (2 * Q.1 * q - Q.2.1) ^ 2 < n := by
      rcases le_or_gt 0 (2 * Q.1 * q - Q.2.1) with h | h
      · have h' : 2 * Q.1 * q - Q.2.1 ≤ s := by linarith
        nlinarith
      · have hAq : 0 ≤ Q.1 * q := mul_nonneg hA.le hq0
        have h' : Q.2.1 - 2 * Q.1 * q ≤ Q.2.1 := by linarith
        nlinarith
    have h4 := four_fval Q q
    rw [hd] at h4
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonneg (by linarith : (0 : ℤ) ≤ 4 * Q.1) hc
    linarith
  · have hy : s + 1 ≤ 2 * Q.1 * (q + 1) - Q.2.1 := by linarith
    have hsq : n < (2 * Q.1 * (q + 1) - Q.2.1) ^ 2 := by nlinarith
    have h4 := four_fval Q (q + 1)
    rw [hd] at h4
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ 4 * Q.1) hc
    linarith

/-- Unicidad: el único `a ≥ 0` con `fval Q a < 0 < fval Q (a + 1)` es `cfQuot Q`. -/
theorem cfQuot_eq_of {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (a : ℕ) (h1 : fval Q a < 0) (h2 : 0 < fval Q ((a : ℤ) + 1)) :
    cfQuot Q = a := by
  obtain ⟨g1, g2⟩ := cfQuot_spec hn Q hs hd
  rcases lt_trichotomy (cfQuot Q) a with h | h | h
  · exfalso
    have := fval_neg_of_le Q hs (a := a) (x := (cfQuot Q : ℤ) + 1) (by positivity)
      (by exact_mod_cast h) h1
    linarith
  · exact h
  · exfalso
    have := fval_neg_of_le Q hs (a := cfQuot Q) (x := (a : ℤ) + 1) (by positivity)
      (by exact_mod_cast h) g1
    linarith

/-! ## Simplicidad y discriminante a lo largo de `cfStep` -/

lemma shift_simple (Q : ℤ × ℤ × ℤ) (hs : simple Q) (j : ℤ) (h : fval Q j < 0) :
    simple (shift Q j) := by
  unfold simple
  exact ⟨hs.1, h⟩

lemma cfStep_simple {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) : simple (cfStep Q) ∧ disc (cfStep Q) = n :=
  ⟨T2_simple _ (shift_simple Q hs _ (cfQuot_spec hn Q hs hd).1), (cfStep_disc Q).trans hd⟩

lemma cfStep_iter_simple {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (k : ℕ) : simple (cfStep^[k] Q) ∧ disc (cfStep^[k] Q) = n := by
  induction k with
  | zero => exact ⟨hs, hd⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact cfStep_simple hn _ ih.1 ih.2

/-! ## `phiInv` sobre los bloques -/

lemma phiInv_shift (Q : ℤ × ℤ × ℤ) (j : ℤ) (h : fval Q (j + 1) < 0) :
    phiInv (shift Q j) = shift Q (j + 1) := by
  have e : (shift Q j).1 + (shift Q j).2.2 - (shift Q j).2.1 = fval Q (j + 1) := by
    simp only [shift, fval]; ring
  have hc : (shift Q j).1 + (shift Q j).2.2 < (shift Q j).2.1 := by linarith
  unfold phiInv
  simp only [hc, ↓reduceIte]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [shift, fval] <;> ring

/-- `phiInv^j Q = shift Q j` (es decir `α ↦ α − j`) mientras `j ≤ ⌊α_Q⌋`. -/
theorem phiInv_iter_shift {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (j : ℕ) (hj : j ≤ cfQuot Q) : phiInv^[j] Q = shift Q j := by
  induction j with
  | zero => simp [shift_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have h := fval_neg_of_le Q hs (a := cfQuot Q) (x := (j : ℤ) + 1) (by positivity)
      (by exact_mod_cast hj) (cfQuot_spec hn Q hs hd).1
    rw [phiInv_shift Q j h]
    push_cast
    rfl

/-- El bloque: `⌊α_Q⌋` pasos de `phiInv` llevan `Q` a `ι (cfStep Q)`. -/
theorem phiInv_block {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) : phiInv^[cfQuot Q] Q = iota (cfStep Q) := by
  rw [phiInv_iter_shift hn Q hs hd _ le_rfl, iota_cfStep]

/-! ## `phiInv` conmuta con `ι` -/

lemma phiInv_iota {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) :
    phiInv (iota Q) = iota (phiInv Q) := by
  have hne := B_ne_AC n hn Q hd
  obtain ⟨A, B, C⟩ := Q
  simp only at hne
  unfold phiInv iota
  split_ifs <;> dsimp only at * <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

lemma phiInv_iter_disc (X : ℤ × ℤ × ℤ) (j : ℕ) : disc (phiInv^[j] X) = disc X := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', B2_disc, ih]

lemma iota_iter_disc (X : ℤ × ℤ × ℤ) (k : ℕ) : disc (iota^[k] X) = disc X := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', T2_disc, ih]

lemma phiInv_iter_iota {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ) (hX : disc X = n)
    (j : ℕ) : phiInv^[j] (iota X) = iota (phiInv^[j] X) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' phiInv j X, ih,
      phiInv_iota hn _ ((phiInv_iter_disc X j).trans hX)]

lemma phiInv_iter_iota_iter {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ)
    (hX : disc X = n) (k j : ℕ) : phiInv^[j] (iota^[k] X) = iota^[k] (phiInv^[j] X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' iota k X, Function.iterate_succ_apply' iota k,
      phiInv_iter_iota hn _ ((iota_iter_disc X k).trans hX), ih]

lemma iota_iter_even (X : ℤ × ℤ × ℤ) (k c : ℕ) (h : k = 2 * c) : iota^[k] X = X := by
  subst h
  rw [Function.iterate_mul]
  exact Function.iterate_fixed (T2_invol X) c

lemma iota_iter_odd (X : ℤ × ℤ × ℤ) (k c : ℕ) (h : k = 2 * c + 1) : iota^[k] X = iota X := by
  subst h
  rw [Function.iterate_succ_apply', iota_iter_even X (2 * c) c rfl]

/-! ## La órbita de `phiInv` recorrida por bloques -/

lemma qsum_succ (Q : ℤ × ℤ × ℤ) (k : ℕ) :
    qsum Q (k + 1) = qsum Q k + cfQuot (cfStep^[k] Q) :=
  Finset.sum_range_succ _ _

/-- `phiInv^(j + a_0 + ⋯ + a_{k−1}) Q = ι^k (shift (cfStep^k Q) j)` para `j ≤ a_k`. -/
theorem phiInv_iter_qsum {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (k j : ℕ) (hj : j ≤ cfQuot (cfStep^[k] Q)) :
    phiInv^[j + qsum Q k] Q = iota^[k] (shift (cfStep^[k] Q) j) := by
  induction k generalizing j with
  | zero =>
    have h0 : qsum Q 0 = 0 := Finset.sum_range_zero _
    rw [h0, add_zero]
    exact phiInv_iter_shift hn Q hs hd j hj
  | succ k ih =>
    obtain ⟨hP's, hP'd⟩ := cfStep_iter_simple hn Q hs hd (k + 1)
    have hsplit : j + qsum Q (k + 1) = j + (cfQuot (cfStep^[k] Q) + qsum Q k) := by
      rw [qsum_succ]; ring
    have e1 : shift (cfStep^[k] Q) (cfQuot (cfStep^[k] Q)) = iota (cfStep^[k + 1] Q) := by
      rw [Function.iterate_succ_apply' cfStep k Q, iota_cfStep]
    rw [hsplit, Function.iterate_add_apply, ih (cfQuot (cfStep^[k] Q)) le_rfl, e1,
      phiInv_iter_iota_iter hn _ ((T2_disc _).trans hP'd) k j,
      phiInv_iter_iota hn _ hP'd j, phiInv_iter_shift hn _ hP's hP'd j hj]
    exact (Function.iterate_succ_apply iota k _).symm

/-! ## Hechos sobre las imágenes de `cfStep` (`α > 1`, `−1 < α^σ < 0`) -/

/-- `α_{cfStep R} > 1`, es decir `fval (cfStep R) 1 < 0`. -/
lemma cfStep_fval_one {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (R : ℤ × ℤ × ℤ) (hs : simple R)
    (hd : disc R = n) : fval (cfStep R) 1 < 0 := by
  rw [cfStep_eq, fval_iota_one, fval_shift, add_comm]
  linarith [(cfQuot_spec hn R hs hd).2]

lemma cfQuot_pos {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (P : ℤ × ℤ × ℤ) (hs : simple P)
    (hd : disc P = n) (h : fval P 1 < 0) : 1 ≤ cfQuot P := by
  by_contra h0
  have h0' : cfQuot P = 0 := by omega
  have h2 := (cfQuot_spec hn P hs hd).2
  rw [h0'] at h2
  simp only [Nat.cast_zero, zero_add] at h2
  linarith

/-- Si `⌊α_R⌋ ≥ 1`, la imagen `cfStep R` tiene `A + B + C > 0` (`α^σ > −1`). -/
lemma cfStep_fval_neg_one {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (R : ℤ × ℤ × ℤ) (hs : simple R)
    (hd : disc R = n) (ha : 1 ≤ cfQuot R) : 0 < fval (cfStep R) (-1) := by
  rw [cfStep_eq, fval_iota_neg_one, fval_shift]
  have := fval_neg_of_le R hs (a := cfQuot R) (x := -1 + (cfQuot R : ℤ)) (by omega) (by omega)
    (cfQuot_spec hn R hs hd).1
  linarith

/-! ## `phi` y `phiInv` tienen el mismo periodo mínimo en `Σ(n)` -/

lemma phiInv_iter_simple {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ) (hs : simple X)
    (hX : disc X = n) (j : ℕ) : simple (phiInv^[j] X) ∧ disc (phiInv^[j] X) = n := by
  induction j with
  | zero => exact ⟨hs, hX⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨B2_simple n hn _ ih.1 ih.2, (B2_disc _).trans ih.2⟩

lemma phiInv_iter_phi_iter {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ) (hs : simple X)
    (hX : disc X = n) (m : ℕ) : phiInv^[m] (phi^[m] X) = X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' phi, Function.iterate_succ_apply phiInv,
      B2_left _ (phi_iter_simple n hn X hs hX m).1, ih]

lemma phi_iter_phiInv_iter {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ) (hs : simple X)
    (hX : disc X = n) (m : ℕ) : phi^[m] (phiInv^[m] X) = X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨h1, h2⟩ := phiInv_iter_simple hn X hs hX m
    rw [Function.iterate_succ_apply' phiInv, Function.iterate_succ_apply phi,
      B2_right n hn _ h1 h2, ih]

lemma phi_phiInv_iff {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ) (hs : simple X)
    (hX : disc X = n) (m : ℕ) : phi^[m] X = X ↔ phiInv^[m] X = X := by
  constructor
  · intro h
    have := phiInv_iter_phi_iter hn X hs hX m
    rwa [h] at this
  · intro h
    have := phi_iter_phiInv_iter hn X hs hX m
    rwa [h] at this

theorem minimalPeriod_phi_eq_phiInv {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ)
    (hs : simple X) (hX : disc X = n) :
    Function.minimalPeriod phi X = Function.minimalPeriod phiInv X := by
  have h : ∀ m, Function.minimalPeriod phi X ∣ m ↔ Function.minimalPeriod phiInv X ∣ m := by
    intro m
    rw [← per_dvd, ← per_dvd]
    exact phi_phiInv_iff hn X hs hX m
  exact Nat.dvd_antisymm ((h _).2 dvd_rfl) ((h _).1 dvd_rfl)

/-! ## El teorema: longitudes por la fracción continua -/

/-- Versión con `phiInv` (`= Φ_CZ`). -/
theorem lengths_cf_phiInv {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (hQ : Q ∈ Function.periodicPts cfStep) :
    Function.minimalPeriod phiInv Q =
      (if Even (Function.minimalPeriod cfStep Q) then 1 else 2) *
        qsum Q (Function.minimalPeriod cfStep Q) := by
  obtain ⟨r, hr_def⟩ : ∃ r, r = Function.minimalPeriod cfStep Q := ⟨_, rfl⟩
  rw [← hr_def]
  have hr : 0 < r := by rw [hr_def]; exact Function.minimalPeriod_pos_of_mem_periodicPts hQ
  have hrQ : cfStep^[r] Q = Q := by rw [hr_def]; exact Function.iterate_minimalPeriod
  have hrP : Function.IsPeriodicPt cfStep r Q := hrQ
  have hdvd_r : ∀ k, cfStep^[k] Q = Q → r ∣ k := by
    intro k hk
    rw [hr_def]
    exact Function.IsPeriodicPt.minimalPeriod_dvd hk
  have hPs := cfStep_iter_simple hn Q hs hd
  -- todo punto del ciclo es imagen de `cfStep`
  have himg : ∀ k, cfStep^[k] Q = cfStep (cfStep^[k + (r - 1)] Q) := by
    intro k
    rw [← Function.iterate_succ_apply' cfStep, show (k + (r - 1)).succ = k + r by omega,
      Function.iterate_add_apply, hrQ]
  have hone : ∀ k, fval (cfStep^[k] Q) 1 < 0 := by
    intro k
    rw [himg k]
    exact cfStep_fval_one hn _ (hPs _).1 (hPs _).2
  have hapos : ∀ k, 1 ≤ cfQuot (cfStep^[k] Q) :=
    fun k => cfQuot_pos hn _ (hPs k).1 (hPs k).2 (hone k)
  have hsum : ∀ k, 0 < fval (cfStep^[k] Q) (-1) := by
    intro k
    rw [himg k]
    exact cfStep_fval_neg_one hn _ (hPs _).1 (hPs _).2 (hapos _)
  have hone0 : fval Q 1 < 0 := hone 0
  have hsum0 : 0 < fval Q (-1) := hsum 0
  -- periodicidad de los cocientes
  have hper_j : ∀ d j, cfStep^[r * d + j] Q = cfStep^[j] Q := by
    intro d j
    rw [add_comm, Function.iterate_add_apply, (hrP.mul_const d).eq]
  have hq_mul : ∀ d, qsum Q (r * d) = d * qsum Q r := by
    intro d
    induction d with
    | zero => simp [qsum]
    | succ d ih =>
      unfold qsum at ih ⊢
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [hper_j d]
      ring
  -- cota superior: `phiInv^S Q = Q`
  have key : ∀ d, phiInv^[qsum Q (r * d)] Q = iota^[r * d] Q := by
    intro d
    have h := phiInv_iter_qsum hn Q hs hd (r * d) 0 (Nat.zero_le _)
    rw [zero_add, (hrP.mul_const d).eq, Nat.cast_zero, shift_zero] at h
    exact h
  have hup : phiInv^[(if Even r then 1 else 2) * qsum Q r] Q = Q := by
    by_cases he : Even r
    · simp only [he, ↓reduceIte, one_mul]
      obtain ⟨c, hc⟩ := he
      have h := key 1
      rw [mul_one] at h
      rw [h]
      exact iota_iter_even Q r c (by omega)
    · simp only [he, ↓reduceIte]
      rw [← hq_mul 2, key 2]
      exact iota_iter_even Q (r * 2) r (by ring)
  -- cota inferior: todo periodo es múltiplo de `S`
  have hqs_ge : ∀ k, k ≤ qsum Q k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => rw [qsum_succ]; have := hapos k; omega
  have hblock : ∀ m, ∃ k, qsum Q k ≤ m ∧ m < qsum Q (k + 1) := by
    intro m
    classical
    have hex : ∃ k, m < qsum Q (k + 1) := ⟨m, by have := hqs_ge (m + 1); omega⟩
    have hspec := Nat.find_spec hex
    have hmin : ∀ k, k < Nat.find hex → ¬ m < qsum Q (k + 1) :=
      fun k hk => Nat.find_min hex hk
    generalize Nat.find hex = K at hspec hmin
    cases K with
    | zero =>
      refine ⟨0, ?_, hspec⟩
      have h0 : qsum Q 0 = 0 := Finset.sum_range_zero _
      omega
    | succ k =>
      refine ⟨k + 1, ?_, hspec⟩
      have := hmin k (by omega)
      omega
  have hdvd : ∀ m, phiInv^[m] Q = Q → (if Even r then 1 else 2) * qsum Q r ∣ m := by
    intro m hm
    obtain ⟨k, hk1, hk2⟩ := hblock m
    rw [qsum_succ] at hk2
    obtain ⟨j, rfl⟩ : ∃ j, m = j + qsum Q k := ⟨m - qsum Q k, by omega⟩
    have hj : j < cfQuot (cfStep^[k] Q) := by omega
    have hform := phiInv_iter_qsum hn Q hs hd k j hj.le
    rw [hm] at hform
    obtain ⟨c, hc | hc⟩ := Nat.even_or_odd' k
    · -- `k` par: `Q = shift (cfStep^k Q) j`, luego `j = 0`
      rw [iota_iter_even _ k c hc] at hform
      have hj0 : j = 0 := by
        by_contra hj0
        have h1 : fval Q (-1) = fval (shift (cfStep^[k] Q) j) (-1) :=
          congrArg (fun X => fval X (-1)) hform
        rw [fval_shift] at h1
        have h2 := fval_neg_of_le _ (hPs k).1 (a := cfQuot (cfStep^[k] Q)) (x := -1 + (j : ℤ))
          (by omega) (by omega) (cfQuot_spec hn _ (hPs k).1 (hPs k).2).1
        linarith
      subst hj0
      rw [Nat.cast_zero, shift_zero] at hform
      obtain ⟨d, hd'⟩ := hdvd_r k hform.symm
      rw [zero_add, hd', hq_mul d]
      by_cases he : Even r
      · simp only [he, ↓reduceIte, one_mul]
        exact Dvd.intro_left d rfl
      · simp only [he, ↓reduceIte]
        have hev : Even (r * d) := by rw [← hd']; exact ⟨c, by omega⟩
        rcases Nat.even_mul.1 hev with h | h
        · exact absurd h he
        · obtain ⟨e, he'⟩ := h
          rw [he']
          exact ⟨e, by ring⟩
    · -- `k` impar: `ι Q = shift (cfStep^k Q) j`, imposible
      exfalso
      rw [iota_iter_odd _ k c hc] at hform
      have h2 := congrArg iota hform
      rw [T2_invol] at h2
      have h3 : fval (iota Q) 1 = fval (shift (cfStep^[k] Q) j) 1 :=
        congrArg (fun X => fval X 1) h2
      rw [fval_iota_one, fval_shift] at h3
      have h4 := fval_neg_of_le _ (hPs k).1 (a := cfQuot (cfStep^[k] Q)) (x := 1 + (j : ℤ))
        (by omega) (by omega) (cfQuot_spec hn _ (hPs k).1 (hPs k).2).1
      linarith
  exact Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd hup)
    (hdvd _ Function.iterate_minimalPeriod)

/-- **Corolario 12(b), forma periódica.** Si `Q` es simple de discriminante `n` no cuadrado y
punto periódico de `cfStep` con periodo mínimo `r`, el periodo mínimo de `phi` en `Q` (el
número `N(𝒜)` de formas simples de la clase) es `Σ_{j<r} ⌊α_{cfStep^j Q}⌋` si `r` es par y el
doble si `r` es impar. -/
theorem lengths_cf {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (hQ : Q ∈ Function.periodicPts cfStep) :
    Function.minimalPeriod phi Q =
      (if Even (Function.minimalPeriod cfStep Q) then 1 else 2) *
        ∑ j ∈ Finset.range (Function.minimalPeriod cfStep Q), cfQuot (cfStep^[j] Q) := by
  rw [minimalPeriod_phi_eq_phiInv hn Q hs hd]
  exact lengths_cf_phiInv hn Q hs hd hQ

theorem lengths_cf_even {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (hQ : Q ∈ Function.periodicPts cfStep)
    (he : Even (Function.minimalPeriod cfStep Q)) :
    Function.minimalPeriod phi Q =
      ∑ j ∈ Finset.range (Function.minimalPeriod cfStep Q), cfQuot (cfStep^[j] Q) := by
  rw [lengths_cf hn Q hs hd hQ]
  simp only [he, ↓reduceIte, one_mul]

theorem lengths_cf_odd {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (hQ : Q ∈ Function.periodicPts cfStep)
    (ho : Odd (Function.minimalPeriod cfStep Q)) :
    Function.minimalPeriod phi Q =
      2 * ∑ j ∈ Finset.range (Function.minimalPeriod cfStep Q), cfQuot (cfStep^[j] Q) := by
  rw [lengths_cf hn Q hs hd hQ]
  simp only [Nat.not_even_iff_odd.2 ho, ↓reduceIte]

/-! ## Forma simple cualquiera: fracción continua eventualmente periódica -/

lemma phiInv_periodic {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ) (hs : simple X)
    (hX : disc X = n) : X ∈ Function.periodicPts phiInv := by
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  obtain ⟨N, hN, hphi⟩ := phi_periodic hn' X hs hX
  exact Function.mk_mem_periodicPts hN ((phi_phiInv_iff hn X hs hX N).1 hphi)

lemma minimalPeriod_phiInv_iota {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (X : ℤ × ℤ × ℤ)
    (hX : disc X = n) :
    Function.minimalPeriod phiInv (iota X) = Function.minimalPeriod phiInv X := by
  have h : ∀ m, Function.minimalPeriod phiInv (iota X) ∣ m ↔
      Function.minimalPeriod phiInv X ∣ m := by
    intro m
    rw [← per_dvd, ← per_dvd, phiInv_iter_iota hn X hX m]
    constructor
    · intro h
      have := congrArg iota h
      rwa [T2_invol, T2_invol] at this
    · intro h
      rw [h]
  exact Nat.dvd_antisymm ((h _).2 dvd_rfl) ((h _).1 dvd_rfl)

lemma minimalPeriod_phiInv_cfStep {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (P : ℤ × ℤ × ℤ)
    (hs : simple P) (hd : disc P = n) :
    Function.minimalPeriod phiInv (cfStep P) = Function.minimalPeriod phiInv P := by
  have e : cfStep P = iota (phiInv^[cfQuot P] P) := by
    rw [phiInv_block hn P hs hd, T2_invol]
  rw [e, minimalPeriod_phiInv_iota hn _ ((phiInv_iter_disc P _).trans hd),
    Function.minimalPeriod_apply_iterate (phiInv_periodic hn P hs hd)]

lemma minimalPeriod_phiInv_cfStep_iter {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) (k : ℕ) :
    Function.minimalPeriod phiInv (cfStep^[k] Q) = Function.minimalPeriod phiInv Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2⟩ := cfStep_iter_simple hn Q hs hd k
    rw [Function.iterate_succ_apply', minimalPeriod_phiInv_cfStep hn _ h1 h2, ih]

/-- La fracción continua de `α_Q` es eventualmente periódica: alguna iterada de `cfStep` es un
punto periódico. -/
theorem cfStep_eventually_periodic {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) : ∃ k, cfStep^[k] Q ∈ Function.periodicPts cfStep := by
  have hmem : ∀ k : ℕ, cfStep^[k] Q ∈ {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n} :=
    fun k => cfStep_iter_simple hn Q hs hd k
  obtain ⟨a, b, hab, h⟩ := (simple_finite n).exists_lt_map_eq_of_forall_mem hmem
  have hp : Function.IsPeriodicPt cfStep (b - a) (cfStep^[a] Q) := by
    show cfStep^[b - a] (cfStep^[a] Q) = cfStep^[a] Q
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
    exact h.symm
  exact ⟨a, Function.mk_mem_periodicPts (by omega) hp⟩

/-- **Corolario 12(b), forma simple cualquiera.** Si `P = cfStep^k Q` está ya en la parte
periódica de la fracción continua de `α_Q`, con periodo mínimo `r`, el periodo mínimo de `phi`
en `Q` es `Σ_{j<r} ⌊α_{cfStep^j P}⌋` si `r` es par y el doble si `r` es impar. -/
theorem lengths_cf_eventually {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ)
    (hs : simple Q) (hd : disc Q = n) (k : ℕ)
    (hk : cfStep^[k] Q ∈ Function.periodicPts cfStep) :
    Function.minimalPeriod phi Q =
      (if Even (Function.minimalPeriod cfStep (cfStep^[k] Q)) then 1 else 2) *
        ∑ j ∈ Finset.range (Function.minimalPeriod cfStep (cfStep^[k] Q)),
          cfQuot (cfStep^[j] (cfStep^[k] Q)) := by
  obtain ⟨h1, h2⟩ := cfStep_iter_simple hn Q hs hd k
  rw [minimalPeriod_phi_eq_phiInv hn Q hs hd, ← minimalPeriod_phiInv_cfStep_iter hn Q hs hd k]
  exact lengths_cf_phiInv hn _ h1 h2 hk

/-! ## Fidelidad: `cfQuot = ⌊α_Q⌋` y `cfStep` es `α ↦ 1 / (α − ⌊α⌋)` -/

lemma quot_sq_bounds {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) :
    (2 * Q.1 * (cfQuot Q : ℤ) - Q.2.1) ^ 2 < disc Q ∧
      disc Q < (2 * Q.1 * ((cfQuot Q : ℤ) + 1) - Q.2.1) ^ 2 ∧
      0 < 2 * Q.1 * ((cfQuot Q : ℤ) + 1) - Q.2.1 := by
  obtain ⟨h1, h2⟩ := cfQuot_spec hn Q hs hd
  have hA := hs.1
  have e1 := four_fval Q (cfQuot Q)
  have e2 := four_fval Q ((cfQuot Q : ℤ) + 1)
  have t1 : 4 * Q.1 * fval Q (cfQuot Q) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) h1
  have t2 : 0 < 4 * Q.1 * fval Q ((cfQuot Q : ℤ) + 1) := mul_pos (by linarith) h2
  have e3 : fval Q ((cfQuot Q : ℤ) + 1) - fval Q (cfQuot Q) =
      (2 * Q.1 * ((cfQuot Q : ℤ) + 1) - Q.2.1) - Q.1 := by
    simp only [fval]; ring
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `cfQuot Q = ⌊α_Q⌋`. -/
theorem cfQuot_eq_floor {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) : (cfQuot Q : ℤ) = ⌊alpha Q⌋ := by
  obtain ⟨h1, h2, h3⟩ := quot_sq_bounds hn Q hs hd
  have hA : (0 : ℝ) < (Q.1 : ℝ) := by exact_mod_cast hs.1
  have hD : (0 : ℝ) ≤ (disc Q : ℝ) := by exact_mod_cast (le_trans (sq_nonneg _) h1.le)
  have hw0 : 0 ≤ Real.sqrt (disc Q : ℝ) := Real.sqrt_nonneg _
  have hw2 : Real.sqrt (disc Q : ℝ) ^ 2 = (disc Q : ℝ) := Real.sq_sqrt hD
  have r1 : (((2 * Q.1 * (cfQuot Q : ℤ) - Q.2.1 : ℤ) : ℝ)) ^ 2 < Real.sqrt (disc Q : ℝ) ^ 2 := by
    rw [hw2]; exact_mod_cast h1
  have r2 : Real.sqrt (disc Q : ℝ) ^ 2 <
      (((2 * Q.1 * ((cfQuot Q : ℤ) + 1) - Q.2.1 : ℤ) : ℝ)) ^ 2 := by
    rw [hw2]; exact_mod_cast h2
  have r3 : (0 : ℝ) < (((2 * Q.1 * ((cfQuot Q : ℤ) + 1) - Q.2.1 : ℤ) : ℝ)) := by
    exact_mod_cast h3
  push_cast at r1 r2 r3
  symm
  rw [Int.floor_eq_iff, alpha]
  push_cast
  rw [le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor
  · nlinarith
  · nlinarith

/-- `α_{cfStep Q} = 1 / (α_Q − ⌊α_Q⌋)`: `cfStep` es el paso de la fracción continua ordinaria. -/
theorem alpha_cfStep {n : ℤ} (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) : alpha (cfStep Q) = 1 / (alpha Q - cfQuot Q) := by
  obtain ⟨h1, -, -⟩ := quot_sq_bounds hn Q hs hd
  have hF := (cfQuot_spec hn Q hs hd).1
  have hA : (0 : ℝ) < (Q.1 : ℝ) := by exact_mod_cast hs.1
  have hD : (0 : ℝ) ≤ (disc Q : ℝ) := by exact_mod_cast (le_trans (sq_nonneg _) h1.le)
  have hw0 : 0 ≤ Real.sqrt (disc Q : ℝ) := Real.sqrt_nonneg _
  have hw2 : Real.sqrt (disc Q : ℝ) ^ 2 = (disc Q : ℝ) := Real.sq_sqrt hD
  have r1 : (((2 * Q.1 * (cfQuot Q : ℤ) - Q.2.1 : ℤ) : ℝ)) ^ 2 < Real.sqrt (disc Q : ℝ) ^ 2 := by
    rw [hw2]; exact_mod_cast h1
  push_cast at r1
  have hFr : ((fval Q (cfQuot Q) : ℤ) : ℝ) < 0 := by exact_mod_cast hF
  have hFe : ((fval Q (cfQuot Q) : ℤ) : ℝ) =
      (Q.1 : ℝ) * (cfQuot Q : ℝ) ^ 2 - (Q.2.1 : ℝ) * (cfQuot Q : ℝ) + (Q.2.2 : ℝ) := by
    simp only [fval]; push_cast; ring
  have hdisc : ((disc Q : ℤ) : ℝ) = (Q.2.1 : ℝ) ^ 2 - 4 * (Q.1 : ℝ) * (Q.2.2 : ℝ) := by
    simp only [disc]; push_cast; ring
  have e1 : alpha (cfStep Q) =
      (-((Q.2.1 : ℝ) - 2 * (cfQuot Q : ℝ) * (Q.1 : ℝ)) + Real.sqrt (disc Q : ℝ)) /
        (2 * -((fval Q (cfQuot Q) : ℤ) : ℝ)) := by
    rw [alpha, cfStep_disc]
    simp only [cfStep_eq, iota, shift]
    push_cast
    ring
  have hA2 : (2 : ℝ) * (Q.1 : ℝ) ≠ 0 := by positivity
  have e2 : alpha Q - (cfQuot Q : ℝ) =
      ((Q.2.1 : ℝ) - 2 * (cfQuot Q : ℝ) * (Q.1 : ℝ) + Real.sqrt (disc Q : ℝ)) / (2 * (Q.1 : ℝ)) := by
    rw [eq_div_iff hA2, sub_mul, alpha, div_mul_cancel₀ _ hA2]
    ring
  have hpos : 0 < (Q.2.1 : ℝ) - 2 * (cfQuot Q : ℝ) * (Q.1 : ℝ) + Real.sqrt (disc Q : ℝ) := by
    nlinarith
  rw [e1, e2, one_div_div, div_eq_div_iff (by linarith) hpos.ne']
  linear_combination hw2 + hdisc + 4 * (Q.1 : ℝ) * hFe

/-! ## El ejemplo de la nota: `p = 229` -/

lemma nsq229 : ∀ k : ℤ, k ^ 2 ≠ 229 := by
  intro k hk
  rcases le_or_gt k 15 with h1 | h1
  · rcases le_or_gt (-15) k with h2 | h2
    · nlinarith
    · nlinarith
  · nlinarith

/-- `t = (15, 1, 1)`, `Q_t = [1, 15, −1]`: `α = (15 + √229)/2 = [15; 15, 15, …]`, periodo `(15)`
de longitud impar, luego `N = 2 · 15 = 30`. -/
theorem ex229_principal : Function.minimalPeriod phi ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) = 30 := by
  have hs : simple ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) := by unfold simple; norm_num
  have hd : disc ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) = 229 := by unfold disc; norm_num
  have hq : cfQuot ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) = 15 :=
    cfQuot_eq_of nsq229 _ hs hd 15 (by unfold fval; norm_num) (by unfold fval; norm_num)
  have hstep : cfStep ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) = (1, 15, -1) := by
    rw [cfStep_eq, hq]
    simp only [iota, shift, fval]
    norm_num
  have hper : ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) ∈ Function.periodicPts cfStep :=
    Function.mk_mem_periodicPts one_pos hstep
  have hmp : Function.minimalPeriod cfStep ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 hstep
  rw [lengths_cf nsq229 _ hs hd hper, hmp, Finset.sum_range_one]
  show (if Even 1 then 1 else 2) * cfQuot ((1 : ℤ), (15 : ℤ), (-1 : ℤ)) = 30
  rw [hq]
  decide

/-- `t = (11, 3, 9)`, `Q_t = [3, 11, −9]`: periodo `(4, 2, 1)` de longitud impar, luego
`N = 2 · 7 = 14`. -/
theorem ex229_seven : Function.minimalPeriod phi ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = 14 := by
  have hs0 : simple ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) := by unfold simple; norm_num
  have hd0 : disc ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = 229 := by unfold disc; norm_num
  have hs1 : simple ((5 : ℤ), (13 : ℤ), (-3 : ℤ)) := by unfold simple; norm_num
  have hd1 : disc ((5 : ℤ), (13 : ℤ), (-3 : ℤ)) = 229 := by unfold disc; norm_num
  have hs2 : simple ((9 : ℤ), (7 : ℤ), (-5 : ℤ)) := by unfold simple; norm_num
  have hd2 : disc ((9 : ℤ), (7 : ℤ), (-5 : ℤ)) = 229 := by unfold disc; norm_num
  have hq0 : cfQuot ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = 4 :=
    cfQuot_eq_of nsq229 _ hs0 hd0 4 (by unfold fval; norm_num) (by unfold fval; norm_num)
  have hq1 : cfQuot ((5 : ℤ), (13 : ℤ), (-3 : ℤ)) = 2 :=
    cfQuot_eq_of nsq229 _ hs1 hd1 2 (by unfold fval; norm_num) (by unfold fval; norm_num)
  have hq2 : cfQuot ((9 : ℤ), (7 : ℤ), (-5 : ℤ)) = 1 :=
    cfQuot_eq_of nsq229 _ hs2 hd2 1 (by unfold fval; norm_num) (by unfold fval; norm_num)
  have h0 : cfStep ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = (5, 13, -3) := by
    rw [cfStep_eq, hq0]; simp only [iota, shift, fval]; norm_num
  have h1 : cfStep ((5 : ℤ), (13 : ℤ), (-3 : ℤ)) = (9, 7, -5) := by
    rw [cfStep_eq, hq1]; simp only [iota, shift, fval]; norm_num
  have h2 : cfStep ((9 : ℤ), (7 : ℤ), (-5 : ℤ)) = (3, 11, -9) := by
    rw [cfStep_eq, hq2]; simp only [iota, shift, fval]; norm_num
  have i1 : cfStep^[1] ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = (5, 13, -3) := h0
  have i2 : cfStep^[2] ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = (9, 7, -5) := by
    show cfStep (cfStep ((3 : ℤ), (11 : ℤ), (-9 : ℤ))) = _
    rw [h0, h1]
  have i3 : Function.IsPeriodicPt cfStep 3 ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) := by
    show cfStep (cfStep (cfStep ((3 : ℤ), (11 : ℤ), (-9 : ℤ)))) = _
    rw [h0, h1, h2]
  have hper : ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) ∈ Function.periodicPts cfStep :=
    Function.mk_mem_periodicPts (by norm_num) i3
  have hmp : Function.minimalPeriod cfStep ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 i3.minimalPeriod_dvd with h | h
    · exfalso
      have hfix := Function.minimalPeriod_eq_one_iff_isFixedPt.1 h
      have : cfStep ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) = ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) := hfix
      rw [h0] at this
      simp at this
    · exact h
  rw [lengths_cf nsq229 _ hs0 hd0 hper, hmp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, i1, i2]
  show (if Even 3 then 1 else 2) * (cfQuot ((3 : ℤ), (11 : ℤ), (-9 : ℤ)) +
    cfQuot ((5 : ℤ), (13 : ℤ), (-3 : ℤ)) + cfQuot ((9 : ℤ), (7 : ℤ), (-5 : ℤ))) = 14
  rw [hq0, hq1, hq2]
  decide

end WindmillLengths

#print axioms WindmillLengths.cfQuot_spec
#print axioms WindmillLengths.phiInv_block
#print axioms WindmillLengths.lengths_cf
#print axioms WindmillLengths.lengths_cf_even
#print axioms WindmillLengths.lengths_cf_odd
#print axioms WindmillLengths.lengths_cf_eventually
#print axioms WindmillLengths.cfStep_eventually_periodic
#print axioms WindmillLengths.cfQuot_eq_floor
#print axioms WindmillLengths.alpha_cfStep
#print axioms WindmillLengths.ex229_principal
#print axioms WindmillLengths.ex229_seven
