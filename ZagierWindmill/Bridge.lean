import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction.Cycles
import ZagierWindmill.Farey

/-!
# Puente entre el mapa de Farey `Φ` (molino de Zagier) y la reducción de Gauss de TauCeti

Fase C de la formalización de la nota sobre el molino de Zagier: el recíproco del lema de
Choie–Zagier.  Dos formas simples de discriminante `n` (no cuadrado) que son `SL₂(ℤ)`-equivalentes
están en el mismo `Φ`-ciclo.

Las definiciones (`phi`, `simple`, `disc`, `act`, …) y los lemas B1, B2, `phi_iter_equiv` vienen de
`ZagierWindmill.Farey`; este módulo es el puente con `IndefiniteReduction` de TauCeti (C1–C3) y, al
final, la dirección difícil del Corolario 9 de la nota.
-/

/-! ## Fase C: el puente -/

namespace WindmillBridge

open WindmillFarey
open TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Traducción de tipos -/

/-- Una terna `(A, B, C)` como forma binaria de TauCeti `A x² + B x y + C y²`. -/
def toB (Q : ℤ × ℤ × ℤ) : BinaryQuadraticForm ℤ := ⟨Q.1, Q.2.1, Q.2.2⟩

/-- La forma de TauCeti como terna. -/
def ofB (f : BinaryQuadraticForm ℤ) : ℤ × ℤ × ℤ := (f.a, f.b, f.c)

@[simp] lemma ofB_toB (Q : ℤ × ℤ × ℤ) : ofB (toB Q) = Q := rfl
@[simp] lemma toB_ofB (f : BinaryQuadraticForm ℤ) : toB (ofB f) = f := rfl

lemma discrim_toB (Q : ℤ × ℤ × ℤ) : (toB Q).discrim = disc Q := by
  simp only [discrim_def, _root_.discrim, toB, disc]

lemma nsq {n : ℤ} (hn : ¬ IsSquare n) : ∀ k : ℤ, k ^ 2 ≠ n :=
  fun k hk => hn ⟨k, by rw [← hk]; ring⟩

/-- La acción `act` es la acción de `SL(2,ℤ)` de TauCeti (`γ • f = f ∘ γ⁻¹`). -/
lemma toB_act (Q : ℤ × ℤ × ℤ) (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), toB (act Q a b c d) = γ • toB Q := by
  have hdet : (!![d, -b; -c, a] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination h
  let γ : SL(2, ℤ) := ⟨!![d, -b; -c, a], hdet⟩
  have h00 : γ 0 0 = d := rfl
  have h01 : γ 0 1 = -b := rfl
  have h10 : γ 1 0 = -c := rfl
  have h11 : γ 1 1 = a := rfl
  refine ⟨γ, ?_⟩
  ext
  · show Q.1 * a ^ 2 + Q.2.1 * a * c + Q.2.2 * c ^ 2 = (γ • toB Q).a
    rw [smul_a, h10, h11]; simp only [toB]; ring
  · show 2 * Q.1 * a * b + Q.2.1 * (a * d + b * c) + 2 * Q.2.2 * c * d = (γ • toB Q).b
    rw [smul_b, h00, h01, h10, h11]; simp only [toB]; ring
  · show Q.1 * b ^ 2 + Q.2.1 * b * d + Q.2.2 * d ^ 2 = (γ • toB Q).c
    rw [smul_c, h00, h01]; simp only [toB]; ring

/-- Equivalencia de `SL₂(ℤ)` entre ternas, en el sentido de `phi_iter_equiv`. -/
def Equiv3 (Q Q' : ℤ × ℤ × ℤ) : Prop :=
  ∃ a b c d : ℤ, a * d - b * c = 1 ∧ Q' = act Q a b c d

lemma Equiv3.smul {Q Q' : ℤ × ℤ × ℤ} (h : Equiv3 Q Q') : ∃ γ : SL(2, ℤ), toB Q' = γ • toB Q := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := h
  exact toB_act Q a b c d hdet

/-! ### Valores no nulos y fórmulas cerradas de `Φ` -/

lemma val_x_ne {n : ℤ} (hn : ¬ IsSquare n) (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) (x : ℤ) :
    Q.1 * x ^ 2 + Q.2.1 * x + Q.2.2 ≠ 0 := by
  intro h
  apply hn
  refine ⟨2 * Q.1 * x + Q.2.1, ?_⟩
  unfold disc at hd
  rw [← hd]
  linear_combination (-4 * Q.1) * h

lemma phi_eq_of_not_lt (P : ℤ × ℤ × ℤ) (h : ¬ (P.1 + P.2.1 + P.2.2 < 0)) :
    phi P = (P.1 + P.2.1 + P.2.2, P.2.1 + 2 * P.2.2, P.2.2) := by
  unfold phi; rw [if_neg h]

lemma phi_eq_of_lt (P : ℤ × ℤ × ℤ) (h : P.1 + P.2.1 + P.2.2 < 0) :
    phi P = (P.1, P.2.1 + 2 * P.1, P.1 + P.2.1 + P.2.2) := by
  unfold phi; rw [if_pos h]

/-- Fórmula cerrada de `Φ^j` mientras `Q(1, i+1) > 0` (tramo de `Q(X, kX+Y)`). -/
lemma phi_iterL (Q : ℤ × ℤ × ℤ) (j : ℕ)
    (h : ∀ i : ℕ, i < j → 0 < Q.1 + ((i : ℤ) + 1) * Q.2.1 + ((i : ℤ) + 1) ^ 2 * Q.2.2) :
    phi^[j] Q = (Q.1 + (j : ℤ) * Q.2.1 + (j : ℤ) ^ 2 * Q.2.2,
      Q.2.1 + 2 * (j : ℤ) * Q.2.2, Q.2.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hj := h j (by omega)
    rw [Function.iterate_succ_apply', ih']
    have hnot : ¬ ((Q.1 + (j : ℤ) * Q.2.1 + (j : ℤ) ^ 2 * Q.2.2) + (Q.2.1 + 2 * (j : ℤ) * Q.2.2)
        + Q.2.2 < 0) := by
      intro hc
      nlinarith [hj, hc]
    rw [phi_eq_of_not_lt _ hnot]
    push_cast
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- Fórmula cerrada de `Φ^j` mientras `Q(i+1, 1) < 0` (tramo de `Q(X+kY, Y)`). -/
lemma phi_iterU (Q : ℤ × ℤ × ℤ) (j : ℕ)
    (h : ∀ i : ℕ, i < j → Q.1 * ((i : ℤ) + 1) ^ 2 + Q.2.1 * ((i : ℤ) + 1) + Q.2.2 < 0) :
    phi^[j] Q = (Q.1, Q.2.1 + 2 * (j : ℤ) * Q.1,
      Q.1 * (j : ℤ) ^ 2 + Q.2.1 * (j : ℤ) + Q.2.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hj := h j (by omega)
    rw [Function.iterate_succ_apply', ih']
    have hlt : (Q.1 + (Q.2.1 + 2 * (j : ℤ) * Q.1)
        + (Q.1 * (j : ℤ) ^ 2 + Q.2.1 * (j : ℤ) + Q.2.2)) < 0 := by
      nlinarith [hj]
    rw [phi_eq_of_lt _ hlt]
    push_cast
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-! ### Inyectividad y periodicidad de `Φ` sobre las formas simples -/

lemma phi_iter_inj {n : ℤ} (hn : ¬ IsSquare n) (k : ℕ) :
    ∀ x y : ℤ × ℤ × ℤ, simple x → disc x = n → simple y → disc y = n →
      phi^[k] x = phi^[k] y → x = y := by
  induction k with
  | zero => intro x y _ _ _ _ h; exact h
  | succ k ih =>
    intro x y hx hxd hy hyd h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have h1 := ih (phi x) (phi y) (T1_simple n (nsq hn) x hx hxd)
      ((T1_disc x).trans hxd) (T1_simple n (nsq hn) y hy hyd) ((T1_disc y).trans hyd) h
    have h2 := congrArg phiInv h1
    rwa [B2_left x hx, B2_left y hy] at h2

lemma simple_finite (n : ℤ) : {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n}.Finite := by
  refine (Set.finite_Icc ((1 : ℤ), -n, -n) (n, n, (-1 : ℤ))).subset ?_
  rintro ⟨A, B, C⟩ ⟨⟨hA, hC⟩, hd⟩
  simp only [simple, disc] at hA hC hd
  have hAC : 0 < A * (-C) := mul_pos hA (by omega)
  have hn0 : 0 < n := by nlinarith [sq_nonneg B]
  have hA1 : A ≤ A * (-C) := by nlinarith
  have hC1 : -C ≤ A * (-C) := by nlinarith
  simp only [Set.mem_Icc, Prod.mk_le_mk]
  refine ⟨⟨by omega, ?_, ?_⟩, ?_, ?_, by omega⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem phi_periodic {n : ℤ} (hn : ¬ IsSquare n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) : ∃ N : ℕ, 0 < N ∧ phi^[N] Q = Q := by
  have hmem : ∀ k : ℕ, phi^[k] Q ∈ {Q : ℤ × ℤ × ℤ | simple Q ∧ disc Q = n} :=
    fun k => phi_iter_simple n (nsq hn) Q hs hd k
  obtain ⟨a, b, hab, h⟩ := (simple_finite n).exists_lt_map_eq_of_forall_mem hmem
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  refine ⟨c, by omega, ?_⟩
  have h2 : phi^[a] (phi^[c] Q) = phi^[a] Q := by
    rw [← Function.iterate_add_apply]; exact h.symm
  exact phi_iter_inj hn a _ _ (phi_iter_simple n (nsq hn) Q hs hd c).1
    (phi_iter_simple n (nsq hn) Q hs hd c).2 hs hd h2

/-- Volver atrás: desde `Φ^i Q` se regresa a `Q` con más iteraciones de `Φ`. -/
lemma phi_back {n : ℤ} (hn : ¬ IsSquare n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (i : ℕ) : ∃ t : ℕ, phi^[t] (phi^[i] Q) = Q := by
  obtain ⟨N, hN, hQ⟩ := phi_periodic hn Q hs hd
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  refine ⟨N' * i, ?_⟩
  rw [← Function.iterate_add_apply]
  have : N' * i + i = (N' + 1) * i := by ring
  rw [this, Function.iterate_mul]
  exact Function.iterate_fixed hQ i

/-! ### C1: toda Φ-ciclo contiene una forma Gauss-reducida, y las reducidas con `A > 0` son simples -/

/-- Si no hay ninguna iterada con `A+B+C < 0`, `C` es constante y `B` decrece: imposible. -/
lemma exists_U {n : ℤ} (hn : ¬ IsSquare n) (Q : ℤ × ℤ × ℤ) (hs : simple Q) (hd : disc Q = n) :
    ∃ k : ℕ, (phi^[k] Q).1 + (phi^[k] Q).2.1 + (phi^[k] Q).2.2 < 0 := by
  by_contra hcon
  push Not at hcon
  have hform : ∀ j : ℕ, (phi^[j] Q).2.2 = Q.2.2 ∧
      (phi^[j] Q).2.1 = Q.2.1 + 2 * (j : ℤ) * Q.2.2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rw [phi_eq_of_not_lt _ (not_lt.mpr (hcon j))]
      refine ⟨ih.1, ?_⟩
      show (phi^[j] Q).2.1 + 2 * (phi^[j] Q).2.2 = Q.2.1 + 2 * ((j + 1 : ℕ) : ℤ) * Q.2.2
      rw [ih.1, ih.2]; push_cast; ring
  obtain ⟨hC, hQs⟩ := hs
  set j : ℕ := n.toNat + Q.2.1.natAbs + 1 with hjdef
  obtain ⟨hRs, hRd⟩ := phi_iter_simple n (nsq hn) Q ⟨hC, hQs⟩ hd j
  have hB := (hform j).2
  have hRC := (hform j).1
  have hn0 : 0 < n := by
    unfold disc at hd; nlinarith [sq_nonneg Q.2.1, mul_pos hC (neg_pos.mpr hQs)]
  have hjn : n ≤ (j : ℤ) := by omega
  have hjB : |Q.2.1| ≤ (j : ℤ) := by rw [Int.abs_eq_natAbs]; omega
  have hjC : (j : ℤ) * Q.2.2 ≤ -(j : ℤ) := by
    nlinarith [mul_nonneg (Int.natCast_nonneg j) (show (0 : ℤ) ≤ -1 - Q.2.2 by omega)]
  have hx : (phi^[j] Q).2.1 ≤ -(n + 1) := by
    rw [hB]
    have := neg_abs_le Q.2.1
    have := le_abs_self Q.2.1
    nlinarith
  have hsq : (phi^[j] Q).2.1 ^ 2 < n := by
    obtain ⟨hA', hC'⟩ := hRs
    unfold disc at hRd
    nlinarith [mul_pos hA' (neg_pos.mpr hC')]
  have h1 : 0 ≤ (-(n + 1) - (phi^[j] Q).2.1) := by linarith
  have h2 : 0 ≤ (-(phi^[j] Q).2.1 + (n + 1)) := by linarith
  nlinarith [mul_nonneg h1 h2]

lemma exists_reduced_of_U {n : ℤ} (hn : ¬ IsSquare n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (hU : Q.1 + Q.2.1 + Q.2.2 < 0) :
    ∃ k : ℕ, (toB (phi^[k] Q)).IsGaussReduced := by
  classical
  obtain ⟨A, B, C⟩ := Q
  obtain ⟨hA, hC⟩ := hs
  simp only at hA hC hU
  have hex : ∃ m : ℕ, 0 < A * (m : ℤ) ^ 2 + B * (m : ℤ) + C := by
    obtain ⟨m, hmx⟩ : ∃ m : ℕ, (m : ℤ) = |B| + (-C) + 1 :=
      ⟨(|B| + (-C) + 1).toNat, Int.toNat_of_nonneg (by have := abs_nonneg B; omega)⟩
    refine ⟨m, ?_⟩
    rw [hmx]
    have ha : 0 ≤ |B| := abs_nonneg B
    have hc : 1 ≤ -C := by omega
    have hx0 : 0 ≤ |B| + (-C) + 1 := by omega
    have h1 : 0 ≤ (B + |B|) * (|B| + (-C) + 1) :=
      mul_nonneg (by have := neg_abs_le B; linarith) hx0
    have h2 : 0 ≤ (A - 1) * (|B| + (-C) + 1) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    nlinarith [mul_nonneg ha (show (0 : ℤ) ≤ -C - 1 by omega), mul_nonneg ha ha, sq_nonneg C]
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, 0 < A * (m : ℤ) ^ 2 + B * (m : ℤ) + C ∧
      ∀ x : ℕ, x < m → A * (x : ℤ) ^ 2 + B * (x : ℤ) + C < 0 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun x hx => ?_⟩
    have h1 := not_lt.mp (Nat.find_min hex hx)
    have h2 : A * (x : ℤ) ^ 2 + B * (x : ℤ) + C ≠ 0 := val_x_ne hn (A, B, C) hd (x : ℤ)
    exact lt_of_le_of_ne h1 h2
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · simp at hm; linarith
    · simp at hm; linarith
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have hit := phi_iterU (A, B, C) (j + 1) (fun i hi => by
    have := hmin (i + 1) (by omega)
    push_cast at this
    simpa using this)
  refine ⟨j + 1, ?_⟩
  rw [hit, isGaussReduced_iff]
  have hj1 := hmin (j + 1) (by omega)
  have hj0 := hmin j (by omega)
  push_cast at hm hj1 hj0 ⊢
  refine ⟨?_, abs_lt.mpr ⟨?_, ?_⟩⟩
  · show A * (A * ((j : ℤ) + 1) ^ 2 + B * ((j : ℤ) + 1) + C) < 0
    exact mul_neg_of_pos_of_neg hA hj1
  · show -(B + 2 * ((j : ℤ) + 1) * A) < A + (A * ((j : ℤ) + 1) ^ 2 + B * ((j : ℤ) + 1) + C)
    nlinarith [hm]
  · show A + (A * ((j : ℤ) + 1) ^ 2 + B * ((j : ℤ) + 1) + C) < B + 2 * ((j : ℤ) + 1) * A
    nlinarith [hj0]

/-- **C1 (existencia)**: todo `Φ`-ciclo de formas simples de discriminante `n` contiene una
forma Gauss-reducida (con `A > 0`, por ser simple). -/
theorem C1_exists_reduced {n : ℤ} (hn : ¬ IsSquare n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) : ∃ k : ℕ, (toB (phi^[k] Q)).IsGaussReduced := by
  obtain ⟨k0, hk0⟩ := exists_U hn Q hs hd
  obtain ⟨hs0, hd0⟩ := phi_iter_simple n (nsq hn) Q hs hd k0
  obtain ⟨k1, hk1⟩ := exists_reduced_of_U hn _ hs0 hd0 hk0
  exact ⟨k1 + k0, by rwa [Function.iterate_add_apply]⟩

/-- **C1 (puente)**: una forma Gauss-reducida con `A > 0` es simple, y está en un `Φ`-ciclo
(`Φ` permuta las formas simples de discriminante `n`). -/
theorem C1_reduced_is_simple {n : ℤ} (hn : ¬ IsSquare n) (R : ℤ × ℤ × ℤ)
    (hR : (toB R).IsGaussReduced) (hA : 0 < R.1) (hd : disc R = n) :
    simple R ∧ ∃ N : ℕ, 0 < N ∧ phi^[N] R = R := by
  have hac : R.1 * R.2.2 < 0 := hR.1
  have hs : simple R := ⟨hA, by nlinarith⟩
  exact ⟨hs, phi_periodic hn R hs hd⟩

/-! ### C2: dos pasos de reducción de Gauss son iteradas de `Φ` -/

/-- Etapa 1: `Φ^j (f) = S • (f.reductionStep)` para algún `j`. -/
lemma stage1 (f : BinaryQuadraticForm ℤ) (hf : f.IsGaussReduced) (hD : ¬ IsSquare f.discrim)
    (hA : 0 < f.a) :
    ∃ j : ℕ, phi^[j] (ofB f) =
      (f.reductionStep.c, -f.reductionStep.b, f.reductionStep.a) := by
  have hg : f.reductionStep.IsGaussReduced := hf.reductionStep hD
  have hfc : f.c < 0 := by have := hf.1; nlinarith
  have hga : f.reductionStep.a = f.c := reductionStep_a f
  have hgc : 0 < f.reductionStep.c := by
    have := hg.1; rw [hga] at this; nlinarith
  have hb : 0 < f.b := hf.b_pos
  have hs0 : 0 ≤ Int.sqrt f.discrim := Int.sqrt_nonneg _
  have h2c : 2 * f.c ≠ 0 := by omega
  have hq_eq := Int.mul_ediv_add_emod (Int.sqrt f.discrim + f.b) (2 * f.c)
  have hr0 := Int.emod_nonneg (Int.sqrt f.discrim + f.b) h2c
  have hr1 := Int.emod_lt_abs (Int.sqrt f.discrim + f.b) h2c
  rw [abs_of_neg (by omega : 2 * f.c < 0)] at hr1
  have hgb := reductionStep_b f
  have hgc' := reductionStep_c f
  set q : ℤ := (Int.sqrt f.discrim + f.b) / (2 * f.c) with hqdef
  set r : ℤ := (Int.sqrt f.discrim + f.b) % (2 * f.c) with hrdef
  have hq : q ≤ 0 := by
    by_contra hqpos
    push Not at hqpos
    nlinarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -q := ⟨(-q).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hqj : q = -(j : ℤ) := by omega
  have hgcj : f.reductionStep.c = f.c * (j : ℤ) ^ 2 + f.b * (j : ℤ) + f.a := by
    rw [hgc', hqj]; ring
  have hgbj : f.reductionStep.b = -f.b - 2 * f.c * (j : ℤ) := by
    rw [hgb]
    rw [hqj] at hq_eq
    linarith
  refine ⟨j, ?_⟩
  have hcond : ∀ i : ℕ, i < j → 0 < (ofB f).1 + ((i : ℤ) + 1) * (ofB f).2.1 +
      ((i : ℤ) + 1) ^ 2 * (ofB f).2.2 := by
    intro i hi
    show 0 < f.a + ((i : ℤ) + 1) * f.b + ((i : ℤ) + 1) ^ 2 * f.c
    have hij : (i : ℤ) + 1 ≤ (j : ℤ) := by exact_mod_cast hi
    have hjpos : (0 : ℤ) < (j : ℤ) := by omega
    have hx1 : (1 : ℤ) ≤ (i : ℤ) + 1 := by omega
    have key : (j : ℤ) * (f.a + ((i : ℤ) + 1) * f.b + ((i : ℤ) + 1) ^ 2 * f.c) =
        ((i : ℤ) + 1) * f.reductionStep.c + ((j : ℤ) - ((i : ℤ) + 1)) * f.a +
          (-f.c) * ((i : ℤ) + 1) * (j : ℤ) * ((j : ℤ) - ((i : ℤ) + 1)) := by
      rw [hgcj]; ring
    have e1 : 0 < ((i : ℤ) + 1) * f.reductionStep.c := mul_pos (by omega) hgc
    have e2 : 0 ≤ ((j : ℤ) - ((i : ℤ) + 1)) * f.a := mul_nonneg (by omega) hA.le
    have e3 : 0 ≤ (-f.c) * ((i : ℤ) + 1) * (j : ℤ) * ((j : ℤ) - ((i : ℤ) + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) hjpos.le) (by omega)
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg hjpos.le (neg_nonneg.mpr hneg)]
  rw [phi_iterL (ofB f) j hcond]
  simp only [ofB, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hgcj]; ring
  · rw [hgbj]; ring
  · rw [hga]

/-- Etapa 2: `Φ^k (g.c, -g.b, g.a) = g.reductionStep`. -/
lemma stage2 (g : BinaryQuadraticForm ℤ) (hg : g.IsGaussReduced) (hD : ¬ IsSquare g.discrim)
    (hgc : 0 < g.c) :
    ∃ k : ℕ, phi^[k] (g.c, -g.b, g.a) = ofB g.reductionStep := by
  have hh : g.reductionStep.IsGaussReduced := hg.reductionStep hD
  have hga : g.a < 0 := by have := hg.1; nlinarith
  have hha : g.reductionStep.a = g.c := reductionStep_a g
  have hhc : g.reductionStep.c < 0 := by
    have := hh.1; rw [hha] at this; nlinarith
  have hb : 0 < g.b := hg.b_pos
  have hs0 : 0 ≤ Int.sqrt g.discrim := Int.sqrt_nonneg _
  have h2c : 2 * g.c ≠ 0 := by omega
  have hq_eq := Int.mul_ediv_add_emod (Int.sqrt g.discrim + g.b) (2 * g.c)
  have hr0 := Int.emod_nonneg (Int.sqrt g.discrim + g.b) h2c
  have hr1 := Int.emod_lt_abs (Int.sqrt g.discrim + g.b) h2c
  rw [abs_of_pos (by omega : 0 < 2 * g.c)] at hr1
  have hhb := reductionStep_b g
  have hhc' := reductionStep_c g
  set q : ℤ := (Int.sqrt g.discrim + g.b) / (2 * g.c) with hqdef
  set r : ℤ := (Int.sqrt g.discrim + g.b) % (2 * g.c) with hrdef
  have hq : 0 ≤ q := by
    by_contra hqneg
    push Not at hqneg
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = q := ⟨q.toNat, Int.toNat_of_nonneg hq⟩
  have hqk : q = (k : ℤ) := hk.symm
  have hhck : g.reductionStep.c = g.c * (k : ℤ) ^ 2 - g.b * (k : ℤ) + g.a := by
    rw [hhc', hqk]
  have hhbk : g.reductionStep.b = -g.b + 2 * g.c * (k : ℤ) := by
    rw [hhb]
    rw [hqk] at hq_eq
    linarith
  refine ⟨k, ?_⟩
  have hcond : ∀ i : ℕ, i < k →
      (g.c, -g.b, g.a).1 * ((i : ℤ) + 1) ^ 2 + (g.c, -g.b, g.a).2.1 * ((i : ℤ) + 1) +
        (g.c, -g.b, g.a).2.2 < 0 := by
    intro i hi
    show g.c * ((i : ℤ) + 1) ^ 2 + (-g.b) * ((i : ℤ) + 1) + g.a < 0
    have hik : (i : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hi
    have hkpos : (0 : ℤ) < (k : ℤ) := by omega
    have hx1 : (1 : ℤ) ≤ (i : ℤ) + 1 := by omega
    have key : (k : ℤ) * (g.c * ((i : ℤ) + 1) ^ 2 + (-g.b) * ((i : ℤ) + 1) + g.a) =
        ((i : ℤ) + 1) * g.reductionStep.c + ((k : ℤ) - ((i : ℤ) + 1)) * g.a -
          g.c * ((i : ℤ) + 1) * (k : ℤ) * ((k : ℤ) - ((i : ℤ) + 1)) := by
      rw [hhck]; ring
    have e1 : ((i : ℤ) + 1) * g.reductionStep.c < 0 := mul_neg_of_pos_of_neg (by omega) hhc
    have e2 : ((k : ℤ) - ((i : ℤ) + 1)) * g.a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hga.le
    have e3 : 0 ≤ g.c * ((i : ℤ) + 1) * (k : ℤ) * ((k : ℤ) - ((i : ℤ) + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hgc.le (by omega)) hkpos.le) (by omega)
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg hkpos.le hneg]
  rw [phi_iterU _ k hcond]
  simp only [ofB, Prod.mk.injEq]
  refine ⟨hha.symm, ?_, ?_⟩
  · rw [hhbk]; ring
  · rw [hhck]; ring

/-- **C2**: para `f` Gauss-reducida con `a > 0` (de discriminante no cuadrado), dos pasos de
reducción de Gauss son una potencia de `Φ`: `Φ^m f = (reductionStep ∘ reductionStep) f`. -/
theorem C2_two_steps (f : BinaryQuadraticForm ℤ) (hf : f.IsGaussReduced)
    (hD : ¬ IsSquare f.discrim) (hA : 0 < f.a) :
    ∃ m : ℕ, phi^[m] (ofB f) = ofB f.reductionStep.reductionStep := by
  have hg : f.reductionStep.IsGaussReduced := hf.reductionStep hD
  have hDg : ¬ IsSquare f.reductionStep.discrim := by rwa [discrim_reductionStep]
  have hfc : f.c < 0 := by have := hf.1; nlinarith
  have hgc : 0 < f.reductionStep.c := by
    have := hg.1; rw [reductionStep_a] at this; nlinarith
  obtain ⟨j, hj⟩ := stage1 f hf hD hA
  obtain ⟨k, hk⟩ := stage2 f.reductionStep hg hDg hgc
  exact ⟨k + j, by rw [Function.iterate_add_apply, hj, hk]⟩

/-- Invariante de la reducción iterada: la imagen sigue reducida, con el mismo discriminante, y
el signo de `a` alterna. -/
lemma RS_iter (f : BinaryQuadraticForm ℤ) (hf : f.IsGaussReduced) (hD : ¬ IsSquare f.discrim)
    (hA : 0 < f.a) (m : ℕ) :
    (reductionStep^[m] f).IsGaussReduced ∧ (reductionStep^[m] f).discrim = f.discrim ∧
      (0 < (reductionStep^[m] f).a ↔ Even m) := by
  induction m with
  | zero => simp [hf, hA]
  | succ m ih =>
    obtain ⟨hT, hTd, hpar⟩ := ih
    have hDT : ¬ IsSquare (reductionStep^[m] f).discrim := by rwa [hTd]
    rw [Function.iterate_succ_apply']
    refine ⟨hT.reductionStep hDT, by rw [discrim_reductionStep, hTd], ?_⟩
    rw [reductionStep_a, Nat.even_add_one, ← hpar]
    have := hT.1
    constructor
    · intro h; intro h'; nlinarith
    · intro h; by_contra h'; push Not at h'; nlinarith

/-- Los iterados pares de la reducción, partiendo de una reducida con `a > 0`, están en el `Φ`-ciclo. -/
lemma RS_even_in_phi_orbit (f : BinaryQuadraticForm ℤ) (hf : f.IsGaussReduced)
    (hD : ¬ IsSquare f.discrim) (hA : 0 < f.a) (l : ℕ) :
    ∃ p : ℕ, phi^[p] (ofB f) = ofB (reductionStep^[2 * l] f) := by
  induction l with
  | zero => exact ⟨0, rfl⟩
  | succ l ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨hT, hTd, hpar⟩ := RS_iter f hf hD hA (2 * l)
    have hTa : 0 < (reductionStep^[2 * l] f).a := hpar.mpr (even_two_mul l)
    have hDT : ¬ IsSquare (reductionStep^[2 * l] f).discrim := by rwa [hTd]
    obtain ⟨m, hm⟩ := C2_two_steps _ hT hDT hTa
    refine ⟨m + p, ?_⟩
    rw [Function.iterate_add_apply, hp, hm]
    have : 2 * (l + 1) = (2 * l + 1) + 1 := by ring
    rw [this, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- `reductionPerm n ^ m` es la `m`-ésima iterada del paso de reducción. -/
lemma perm_pow_val (D : ℤ) [Fact (¬ IsSquare D)] (f : gaussReducedForms D) (m : ℕ) :
    (((reductionPerm D ^ m) f : gaussReducedForms D) : BinaryQuadraticForm ℤ) =
      reductionStep^[m] (f : BinaryQuadraticForm ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_reductionPerm_apply, ih,
      Function.iterate_succ_apply']

/-- **C2 (forma de TauCeti)**: `reductionPerm n ^ 2` sobre una reducida con `a > 0` es una potencia
de `Φ`. (Un solo paso `reductionPerm` cambia el signo de `a`: no puede ser una iterada de `Φ`,
que conserva `A > 0`.) -/
theorem C2_reductionPerm_sq {n : ℤ} [Fact (¬ IsSquare n)] (f : gaussReducedForms n)
    (hA : 0 < (f : BinaryQuadraticForm ℤ).a) :
    ∃ m : ℕ, phi^[m] (ofB (f : BinaryQuadraticForm ℤ)) =
      ofB (((reductionPerm n ^ 2) f : gaussReducedForms n) : BinaryQuadraticForm ℤ) := by
  obtain ⟨hd, hr⟩ := mem_gaussReducedForms.mp f.property
  have hD : ¬ IsSquare (f : BinaryQuadraticForm ℤ).discrim := by rw [hd]; exact Fact.out
  obtain ⟨m, hm⟩ := C2_two_steps _ hr hD hA
  refine ⟨m, ?_⟩
  rw [hm, perm_pow_val]
  simp

/-! ### C3 -/

/-- **C3 (objetivo)**: dos formas simples de discriminante `n` (no cuadrado) que son
`SL₂(ℤ)`-equivalentes están en el mismo `Φ`-ciclo: `∃ k, Φ^k Q = Q'`. -/
theorem C3 {n : ℤ} (hn : ¬ IsSquare n) (Q Q' : ℤ × ℤ × ℤ)
    (hQ : simple Q) (hQd : disc Q = n) (hQ' : simple Q') (hQ'd : disc Q' = n)
    (heq : ∃ a b c d : ℤ, a * d - b * c = 1 ∧ Q' = act Q a b c d) :
    ∃ k : ℕ, phi^[k] Q = Q' := by
  haveI : Fact (¬ IsSquare n) := ⟨hn⟩
  -- 1. llevar cada una a una reducida de su ciclo
  obtain ⟨i, hi⟩ := C1_exists_reduced hn Q hQ hQd
  obtain ⟨i', hi'⟩ := C1_exists_reduced hn Q' hQ' hQ'd
  set R := phi^[i] Q with hRdef
  set R' := phi^[i'] Q' with hR'def
  obtain ⟨hRs, hRd⟩ := phi_iter_simple n (nsq hn) Q hQ hQd i
  obtain ⟨hR's, hR'd⟩ := phi_iter_simple n (nsq hn) Q' hQ' hQ'd i'
  -- 2. R y R' son SL₂-equivalentes (en el sentido de TauCeti)
  obtain ⟨a1, b1, c1, d1, det1, e1⟩ := phi_iter_equiv Q i
  obtain ⟨a2, b2, c2, d2, det2, e2⟩ := phi_iter_equiv Q' i'
  obtain ⟨γ1, hγ1⟩ := Equiv3.smul (Q := Q) (Q' := R) ⟨a1, b1, c1, d1, det1, e1⟩
  obtain ⟨γ2, hγ2⟩ := Equiv3.smul (Q := Q') (Q' := R') ⟨a2, b2, c2, d2, det2, e2⟩
  obtain ⟨γ, hγ⟩ := Equiv3.smul (Q := Q) (Q' := Q') heq
  have hsm : (γ2 * γ * γ1⁻¹) • toB R = toB R' := by
    rw [hγ1, hγ2, hγ, mul_smul, mul_smul, inv_smul_smul]
  -- 3. Gauss: mismo ciclo de la reducción
  have hmemR : toB R ∈ gaussReducedForms n :=
    mem_gaussReducedForms.mpr ⟨by rw [discrim_toB, hRd], hi⟩
  have hmemR' : toB R' ∈ gaussReducedForms n :=
    mem_gaussReducedForms.mpr ⟨by rw [discrim_toB, hR'd], hi'⟩
  have hcyc := sameCycle_reductionPerm_of_smul_eq (D := n)
    (f := ⟨toB R, hmemR⟩) (g := ⟨toB R', hmemR'⟩) (γ := γ2 * γ * γ1⁻¹) hsm
  obtain ⟨m, hm⟩ := hcyc.exists_nat_pow_eq
  have hmv := congrArg Subtype.val hm
  rw [perm_pow_val] at hmv
  simp only [toB_ofB] at hmv
  -- 4. paridad: m es par
  have hD : ¬ IsSquare (toB R).discrim := by rw [discrim_toB, hRd]; exact hn
  have hRa : 0 < (toB R).a := hRs.1
  have hR'a : 0 < (toB R').a := hR's.1
  obtain ⟨_, _, hpar⟩ := RS_iter (toB R) hi hD hRa m
  rw [hmv] at hpar
  have hev : Even m := hpar.mp hR'a
  obtain ⟨l, hl⟩ := hev
  -- 5. R' está en el Φ-ciclo de R
  obtain ⟨p, hp⟩ := RS_even_in_phi_orbit (toB R) hi hD hRa l
  have hl2 : 2 * l = m := by omega
  rw [hl2, hmv] at hp
  simp only [ofB_toB] at hp
  -- 6. cerrar: Q' = Φ^t R'
  obtain ⟨t, ht⟩ := phi_back hn Q' hQ' hQ'd i'
  refine ⟨t + p + i, ?_⟩
  calc phi^[t + p + i] Q = phi^[t] (phi^[p] (phi^[i] Q)) := by
        rw [Function.iterate_add_apply, Function.iterate_add_apply]
    _ = phi^[t] R' := by rw [← hRdef, hp]
    _ = Q' := ht

/-! ### Corolario 9, dirección difícil

Si la forma `toForm t = [y, x, -z]` representa `1` o `-1`, entonces `t` está en la `g`-órbita de
`(1, 1, (n-1)/4)`.  Representar `±1` da una matriz de `SL₂(ℤ)` que lleva la forma a `[±1, B, C]`;
una traslación fija `B = 1`; el signo `-1` se pasa a `+1` con el espejo `ι` (Lema 3); C3 da el
`Φ`-ciclo común y B4 lo traslada al molino. -/

/-- Representar `ε = ±1` en `(u, v)` completa `(u, v)` a una matriz de determinante `1`. -/
lemma first_col (Q : ℤ × ℤ × ℤ) (u v ε : ℤ) (hε : ε = 1 ∨ ε = -1) (h : WindmillFarey.eval Q u v = ε) :
    ∃ b d : ℤ, u * d - b * v = 1 ∧ (act Q u b v d).1 = ε := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨-(ε * (Q.2.2 * v)), ε * (Q.1 * u + Q.2.1 * v), ?_, ?_⟩
  · have key : u * (ε * (Q.1 * u + Q.2.1 * v)) - -(ε * (Q.2.2 * v)) * v = ε * WindmillFarey.eval Q u v := by
      simp only [WindmillFarey.eval]; ring
    rw [key, h, hε2]
  · show Q.1 * u ^ 2 + Q.2.1 * u * v + Q.2.2 * v ^ 2 = ε
    exact h

/-- Una forma de discriminante `n ≡ 1 (mod 4)` que representa `ε = ±1` es `SL₂(ℤ)`-equivalente
a `[ε, 1, -ε (n-1)/4]`. -/
lemma normalize (n : ℤ) (h4 : n % 4 = 1) (Q : ℤ × ℤ × ℤ) (hd : disc Q = n) (u v ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (h : WindmillFarey.eval Q u v = ε) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ act Q a b c d = (ε, 1, -ε * ((n - 1) / 4)) := by
  obtain ⟨b, d, hdet, hR1⟩ := first_col Q u v ε hε h
  have hRd : disc (act Q u b v d) = n := (act_disc Q u b v d (Or.inl hdet)).trans hd
  generalize hR : act Q u b v d = R at hR1 hRd
  obtain ⟨A, B, C⟩ := R
  simp only at hR1
  have hRd' : B ^ 2 - 4 * A * C = n := hRd
  obtain ⟨m, hm⟩ : ∃ m, B = 2 * m + 1 := by
    rcases Int.even_or_odd B with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      have : n = 4 * (m * m - A * C) := by rw [← hRd', hm]; ring
      omega
    · exact ⟨m, hm⟩
  obtain ⟨j, hj⟩ : ∃ j, n = 4 * j + 1 := ⟨(n - 1) / 4, by omega⟩
  have hjj : (n - 1) / 4 = j := by omega
  rw [hjj]
  subst hm
  rcases hε with rfl | rfl
  · subst hR1
    have hjC : j = m ^ 2 + m - C := by nlinarith
    refine ⟨u * 1 + b * 0, u * (-1 * m) + b * 1, v * 1 + d * 0, v * (-1 * m) + d * 1,
      by linear_combination hdet, ?_⟩
    rw [← act_comp Q u b v d 1 (-1 * m) 0 1, hR]
    simp only [act, Prod.mk.injEq]
    refine ⟨by ring, by ring, ?_⟩
    rw [hjC]; ring
  · subst hR1
    have hjC : j = m ^ 2 + m + C := by nlinarith
    refine ⟨u * 1 + b * 0, u * (-(-1) * m) + b * 1, v * 1 + d * 0, v * (-(-1) * m) + d * 1,
      by linear_combination hdet, ?_⟩
    rw [← act_comp Q u b v d 1 (-(-1) * m) 0 1, hR]
    simp only [act, Prod.mk.injEq]
    refine ⟨by ring, by ring, ?_⟩
    rw [hjC]; ring

/-- El inverso de una matriz de determinante `1` deshace la acción. -/
lemma act_inv (Q : ℤ × ℤ × ℤ) (a b c d : ℤ) (h : a * d - b * c = 1) :
    act (act Q a b c d) d (-b) (-c) a = Q := by
  rw [act_comp]
  have e1 : a * d + b * -c = 1 := by linarith
  have e2 : a * -b + b * a = 0 := by ring
  have e3 : c * d + d * -c = 0 := by ring
  have e4 : c * -b + d * a = 1 := by linarith
  rw [e1, e2, e3, e4, act_id]

/-- `Φ` conmuta con el espejo `ι` sobre las formas simples de discriminante no cuadrado. -/
lemma phi_iter_iota (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (Q : ℤ × ℤ × ℤ) (hs : simple Q)
    (hd : disc Q = n) (k : ℕ) : phi^[k] (iota Q) = iota (phi^[k] Q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, hdk⟩ := phi_iter_simple n hn Q hs hd k
    have h0 : (phi^[k] Q).1 + (phi^[k] Q).2.1 + (phi^[k] Q).2.2 ≠ 0 := fun h0 =>
      hn _ ((disc_of_sum_zero h0).symm.trans hdk)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T3_comm _ h0]

/-- **Corolario 9 (dirección difícil)**: si `t ∈ S(n)` y la forma `toForm t = [y, x, -z]`
representa `1` o `-1`, entonces `t` está en la `g`-órbita de `(1, 1, (n-1)/4)`. -/
theorem Cor9_hard (n : ℤ) (hn : ∀ k : ℤ, k ^ 2 ≠ n) (h4 : n % 4 = 1) (t : ℤ × ℤ × ℤ)
    (ht : InS n t)
    (hrep : ∃ u v : ℤ, WindmillFarey.eval (toForm t) u v = 1 ∨ WindmillFarey.eval (toForm t) u v = -1) :
    ∃ k : ℕ, g^[k] ((1 : ℤ), (1 : ℤ), (n - 1) / 4) = t := by
  have hn' : ¬ IsSquare n := fun ⟨r, hr⟩ => hn r (by rw [hr]; ring)
  obtain ⟨hs, hd, hb⟩ := toForm_props n t ht
  obtain ⟨j, hj⟩ : ∃ j, n = 4 * j + 1 := ⟨(n - 1) / 4, by omega⟩
  have hjj : (n - 1) / 4 = j := by omega
  have hj0 : 0 < j := by
    obtain ⟨hx, hy, hz, he⟩ := ht
    nlinarith [mul_pos hy hz, sq_nonneg t.1]
  rw [hjj]
  have h0 : InS n ((1 : ℤ), (1 : ℤ), j) :=
    ⟨by norm_num, by norm_num, hj0, by show (1 : ℤ) ^ 2 + 4 * 1 * j = n; linarith⟩
  have hP : simple ((1 : ℤ), (1 : ℤ), -j) := ⟨by show (0 : ℤ) < 1; norm_num, by show -j < 0; omega⟩
  have hPd : disc ((1 : ℤ), (1 : ℤ), -j) = n := by
    show (1 : ℤ) ^ 2 - 4 * 1 * (-j) = n; linarith
  have e0 : toForm ((1 : ℤ), (1 : ℤ), j) = (1, 1, -j) := rfl
  have hrepeq : rep (toForm t) = toForm t := by simp [rep, hb]
  obtain ⟨u, v, h | h⟩ := hrep
  · obtain ⟨a, b, c, d, hdet, he⟩ := normalize n h4 (toForm t) hd u v 1 (Or.inl rfl) h
    rw [hjj] at he
    have he2 : act (toForm t) a b c d = ((1 : ℤ), (1 : ℤ), -j) := by rw [he]; simp
    have hinv := act_inv (toForm t) a b c d hdet
    rw [he2] at hinv
    obtain ⟨k, hk⟩ := C3 hn' ((1 : ℤ), (1 : ℤ), -j) (toForm t) hP hPd hs hd
      ⟨d, -b, -c, a, by linarith, hinv.symm⟩
    refine ⟨k, ?_⟩
    have hB := B4_orbit n hn h4 _ h0 k
    rw [e0, hk, hrepeq] at hB
    have := congrArg ofForm hB
    rwa [ofForm_toForm, ofForm_toForm] at this
  · obtain ⟨a, b, c, d, hdet, he⟩ := normalize n h4 (toForm t) hd u v (-1) (Or.inr rfl) h
    rw [hjj] at he
    have he2 : act (toForm t) a b c d = ((-1 : ℤ), (1 : ℤ), j) := by rw [he]; simp
    have hL := L3_iota_act ((1 : ℤ), (1 : ℤ), -j)
    simp only [neg_neg] at hL
    have hcomp := act_comp (toForm t) a b c d 0 1 (-1) 0
    rw [he2] at hcomp
    simp only [mul_zero, zero_add, mul_one, add_zero, mul_neg] at hcomp
    have hE : iota ((1 : ℤ), (1 : ℤ), -j) = act (toForm t) (-b) a (-d) c := by
      rw [hL, hcomp]
    have hdet' : (-b) * c - a * (-d) = 1 := by linarith
    have hinv := act_inv (toForm t) (-b) a (-d) c hdet'
    rw [← hE] at hinv
    obtain ⟨k, hk⟩ := C3 hn' (iota ((1 : ℤ), (1 : ℤ), -j)) (toForm t) (T2_simple _ hP)
      ((T2_disc _).trans hPd) hs hd ⟨c, -a, - -d, -b, by linarith, hinv.symm⟩
    rw [phi_iter_iota n hn _ hP hPd k] at hk
    refine ⟨k, ?_⟩
    have hB := B4_orbit n hn h4 _ h0 k
    have hPk := (phi_iter_simple n hn _ hP hPd k).2
    have hne := B_ne_zero n h4 _ hPk
    rw [e0, ← rep_iota _ hne, hk, hrepeq] at hB
    have := congrArg ofForm hB
    rwa [ofForm_toForm, ofForm_toForm] at this

end WindmillBridge

#print axioms WindmillBridge.C1_exists_reduced
#print axioms WindmillBridge.C1_reduced_is_simple
#print axioms WindmillBridge.C2_two_steps
#print axioms WindmillBridge.C2_reductionPerm_sq
#print axioms WindmillBridge.C3
#print axioms WindmillBridge.Cor9_hard
