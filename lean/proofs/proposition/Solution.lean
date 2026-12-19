import Mathlib
import Target

private lemma basisDelta_self {X : Type} (x : X) : basisDelta x x = 1 := by
  simp [basisDelta]

private lemma basisDelta_ne {X : Type} {x y : X} (h : x ≠ y) : basisDelta x y = 0 := by
  simp [basisDelta, h]

private lemma basisDelta_symm {X : Type} (x y : X) : basisDelta x y = basisDelta y x := by
  classical
  by_cases h : x = y
  · subst h; rfl
  · rw [basisDelta_ne h, basisDelta_ne (Ne.symm h)]

private lemma star_basisDelta {X : Type} (x y : X) : star (basisDelta x y) = basisDelta x y := by
  classical
  by_cases h : x = y
  · subst h; simp [basisDelta]
  · simp [basisDelta, h]

private lemma sum_basisDelta_mul {X : Type} [Fintype X] (x : X) (g : X → ℂ) :
    (∑ y : X, basisDelta y x * g y) = g x := by
  classical
  simp [basisDelta]

private lemma sum_basisDelta_mul' {X : Type} [Fintype X] (x : X) (g : X → ℂ) :
    (∑ y : X, basisDelta x y * g y) = g x := by
  classical
  simp [basisDelta]

private lemma sum_mul_basisDelta {X : Type} [Fintype X] (x : X) (g : X → ℂ) :
    (∑ y : X, g y * basisDelta y x) = g x := by
  classical
  simp [basisDelta]

private lemma prod_basisDelta_pi {n : ℕ} {α : Fin n → Type} (x y : (k : Fin n) → α k) :
    (∏ k : Fin n, basisDelta (x k) (y k)) = basisDelta x y := by
  classical
  by_cases h : x = y
  · subst h
    simp [basisDelta]
  · rw [basisDelta_ne h]
    have hne : ∃ k : Fin n, x k ≠ y k := by
      by_contra hall
      apply h
      funext k
      by_contra hk
      exact hall ⟨k, hk⟩
    rcases hne with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (basisDelta_ne hk)

private lemma isUnitaryMatrix_of_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) :
    IsUnitaryMatrix (fun y x => basisDelta y (e x)) := by
  constructor
  · intro x x'
    calc
      (∑ y : Y, star (basisDelta y (e x)) * basisDelta y (e x'))
          = ∑ y : Y, basisDelta y (e x) * basisDelta y (e x') := by
            simp_rw [star_basisDelta]
      _ = basisDelta (e x) (e x') := sum_basisDelta_mul (e x) (fun y => basisDelta y (e x'))
      _ = basisDelta x x' := by
            classical
            by_cases h : x = x'
            · subst h; simp [basisDelta]
            · rw [basisDelta_ne h, basisDelta_ne (fun h' => h (e.injective h'))]
  · intro y y'
    calc
      (∑ x : X, basisDelta y (e x) * star (basisDelta y' (e x)))
          = ∑ x : X, basisDelta y (e x) * basisDelta y' (e x) := by
            simp_rw [star_basisDelta]
      _ = ∑ z : Y, basisDelta y z * basisDelta y' z := by
            exact Fintype.sum_equiv e _ (fun z => basisDelta y z * basisDelta y' z) (fun _ => rfl)
      _ = basisDelta y' y := sum_basisDelta_mul' y (fun z => basisDelta y' z)
      _ = basisDelta y y' := basisDelta_symm y' y

private lemma process_sum_det {n : ℕ} {a b : Fin n → ℕ}
    {ω : Configuration b → Configuration a} (hω : IsProcessFunction ω)
    (h : (k : Fin n) → Wire a k → Wire b k) :
    (∑ o : Configuration b, ∏ k : Fin n, basisDelta (o k) (h k (ω o k))) = 1 := by
  classical
  rcases hω h with ⟨i0, hi0, huniq⟩
  let o0 : Configuration b := fun k => h k (i0 k)
  have ho0 : ∀ k, o0 k = h k (ω o0 k) := by
    intro k
    have hωo0 : ω o0 = i0 := hi0
    simp [o0, hωo0]
  rw [Finset.sum_eq_single o0]
  · rw [prod_basisDelta_pi]
    have hfun : o0 = (fun k => h k (ω o0 k)) := funext ho0
    rw [← hfun]
    exact basisDelta_self o0
  · intro o _ hne
    rw [prod_basisDelta_pi]
    apply basisDelta_ne
    intro heq
    have hi : ω (fun k => h k (ω o k)) = ω o := by
      have : (fun k => h k (ω o k)) = o := heq.symm
      rw [this]
    have hωeq : ω o = i0 := huniq (ω o) hi
    apply hne
    funext k
    have hk := congrFun heq k
    rw [hk, hωeq]
  · intro hmem
    exact (hmem (Finset.mem_univ o0)).elim

private lemma process_sum_multilinear {n : ℕ} {a b : Fin n → ℕ}
    {ω : Configuration b → Configuration a} (hω : IsProcessFunction ω) :
    ∀ (m : ℕ), m ≤ n →
      ∀ (A : (k : Fin n) → Wire b k → Wire a k → ℂ) (c : Fin n → ℂ),
        (∀ k : Fin n, k.val < m → ∀ x : Wire a k, (∑ o : Wire b k, A k o x) = c k) →
        (∀ k : Fin n, m ≤ k.val →
          ∃ h : Wire a k → Wire b k, c k = 1 ∧ ∀ o x, A k o x = basisDelta o (h x)) →
        (∑ o : Configuration b, ∏ k : Fin n, A k (o k) (ω o k)) = ∏ k : Fin n, c k := by
  intro m
  induction m with
  | zero =>
    intro _ A c _ hdet
    have hchoice : ∀ k : Fin n, ∃ h : Wire a k → Wire b k,
        c k = 1 ∧ ∀ o x, A k o x = basisDelta o (h x) :=
      fun k => hdet k (Nat.zero_le _)
    choose h hc hA using hchoice
    have hprod_c : (∏ k : Fin n, c k) = 1 := by
      simp [hc]
    rw [hprod_c]
    have hsum : (∑ o : Configuration b, ∏ k : Fin n, A k (o k) (ω o k)) =
        ∑ o : Configuration b, ∏ k : Fin n, basisDelta (o k) (h k (ω o k)) := by
      refine Finset.sum_congr rfl fun o _ => ?_
      refine Finset.prod_congr rfl fun k _ => ?_
      exact hA k (o k) (ω o k)
    rw [hsum]
    exact process_sum_det hω h
  | succ m ih =>
    intro hm A c hlt hge
    classical
    let k0 : Fin n := ⟨m, hm⟩
    let o0 : Wire b k0 := 0
    let h0 : Wire a k0 → Wire b k0 := fun _ => o0
    let B : Wire b k0 → Wire a k0 → ℂ := fun ov x => A k0 ov x - c k0 * basisDelta ov o0
    have hB_sum : ∀ x : Wire a k0, (∑ ov : Wire b k0, B ov x) = 0 := by
      intro x
      have hAx : (∑ ov : Wire b k0, A k0 ov x) = c k0 := hlt k0 (Nat.lt_succ_self m) x
      calc
        (∑ ov : Wire b k0, (A k0 ov x - c k0 * basisDelta ov o0))
            = (∑ ov : Wire b k0, A k0 ov x) - c k0 * (∑ ov : Wire b k0, basisDelta ov o0) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = c k0 - c k0 * 1 := by
              rw [hAx]
              have h1 : (∑ ov : Wire b k0, basisDelta ov o0) = 1 := by
                simpa using sum_basisDelta_mul o0 (fun _ => (1 : ℂ))
              rw [h1]
        _ = 0 := by ring
    let h_upd : Wire a k0 → Wire b k0 → Wire a k0 → Wire b k0 :=
      fun x ov y => if y = x then ov else o0
    have hA_decomp : ∀ (o' : Wire b k0) (y : Wire a k0),
        A k0 o' y = c k0 * basisDelta o' (h0 y) +
          ∑ x : Wire a k0, ∑ ov : Wire b k0,
            B ov x * (basisDelta o' (h_upd x ov y) - basisDelta o' (h0 y)) := by
      intro o' y
      have hinner : (∑ x : Wire a k0, ∑ ov : Wire b k0,
          B ov x * (basisDelta o' (h_upd x ov y) - basisDelta o' (h0 y))) = B o' y := by
        rw [Finset.sum_eq_single y]
        · calc
            (∑ ov : Wire b k0, B ov y * (basisDelta o' (h_upd y ov y) - basisDelta o' (h0 y)))
                = (∑ ov : Wire b k0, B ov y * basisDelta o' ov) -
                    (∑ ov : Wire b k0, B ov y) * basisDelta o' o0 := by
                  simp [h_upd, h0, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = (∑ ov : Wire b k0, B ov y * basisDelta ov o') - 0 * basisDelta o' o0 := by
                  rw [hB_sum y]
                  congr 1
                  refine Finset.sum_congr rfl fun ov _ => ?_
                  rw [basisDelta_symm o' ov]
            _ = B o' y := by
                  rw [zero_mul, sub_zero]
                  exact sum_mul_basisDelta o' (fun ov => B ov y)
        · intro x _ hxy
          have hyx : y ≠ x := Ne.symm hxy
          simp [h_upd, h0, hyx]
        · intro hy
          exact (hy (Finset.mem_univ y)).elim
      rw [hinner]
      simp [B, h0]
    have heval : ∀ (f : Wire a k0 → Wire b k0),
        (∑ o : Configuration b,
          basisDelta (o k0) (f (ω o k0)) *
            ∏ k ∈ Finset.univ.erase k0, A k (o k) (ω o k)) =
          ∏ k ∈ Finset.univ.erase k0, c k := by
      intro f
      let A' : (k : Fin n) → Wire b k → Wire a k → ℂ :=
        fun k => if hk : k = k0 then hk ▸ (fun ov x => basisDelta ov (f x)) else A k
      let c' : Fin n → ℂ := fun k => if k = k0 then 1 else c k
      have hlt' : ∀ k : Fin n, k.val < m → ∀ x : Wire a k, (∑ o : Wire b k, A' k o x) = c' k := by
        intro k hk x
        have hne : k ≠ k0 := fun h => Nat.ne_of_lt hk (by simpa [k0] using congrArg Fin.val h)
        simp [A', c', hne]
        exact hlt k (Nat.lt_succ_of_lt hk) x
      have hge' : ∀ k : Fin n, m ≤ k.val →
          ∃ h : Wire a k → Wire b k, c' k = 1 ∧ ∀ o x, A' k o x = basisDelta o (h x) := by
        intro k hk
        by_cases hkk0 : k = k0
        · subst hkk0
          exact ⟨f, by simp [c'], fun o x => by simp [A']⟩
        · have hgt : m + 1 ≤ k.val := by
            have hne : k.val ≠ m := fun h => hkk0 (Fin.ext h)
            omega
          rcases hge k hgt with ⟨h, hc, hA⟩
          exact ⟨h, by simp [c', hkk0, hc], fun o x => by simp [A', hkk0, hA]⟩
      have hih := ih (Nat.le_of_lt hm) A' c' hlt' hge'
      have hlhs : (∑ o : Configuration b, ∏ k : Fin n, A' k (o k) (ω o k)) =
          ∑ o : Configuration b,
            basisDelta (o k0) (f (ω o k0)) *
              ∏ k ∈ Finset.univ.erase k0, A k (o k) (ω o k) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun k => A' k (o k) (ω o k)) (Finset.mem_univ k0)]
        have hk0_eq : A' k0 (o k0) (ω o k0) = basisDelta (o k0) (f (ω o k0)) := by
          simp [A']
        rw [hk0_eq]
        congr 1
        refine Finset.prod_congr rfl fun k hk => ?_
        have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
        simp [A', hne]
      have hrhs : (∏ k : Fin n, c' k) = ∏ k ∈ Finset.univ.erase k0, c k := by
        rw [← Finset.mul_prod_erase Finset.univ c' (Finset.mem_univ k0)]
        simp only [c', ite_true, one_mul]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
        simp [hne]
      rw [← hlhs, ← hrhs]
      exact hih
    let R : Configuration b → ℂ := fun o => ∏ k ∈ Finset.univ.erase k0, A k (o k) (ω o k)
    have hsplit : (∑ o : Configuration b, ∏ k : Fin n, A k (o k) (ω o k)) =
        c k0 * (∑ o : Configuration b, basisDelta (o k0) (h0 (ω o k0)) * R o) +
          ∑ x : Wire a k0, ∑ ov : Wire b k0, B ov x *
            ((∑ o : Configuration b, basisDelta (o k0) (h_upd x ov (ω o k0)) * R o) -
             (∑ o : Configuration b, basisDelta (o k0) (h0 (ω o k0)) * R o)) := by
      calc
        (∑ o : Configuration b, ∏ k : Fin n, A k (o k) (ω o k))
            = ∑ o : Configuration b, A k0 (o k0) (ω o k0) * R o := by
              refine Finset.sum_congr rfl fun o _ => ?_
              rw [← Finset.mul_prod_erase Finset.univ (fun k => A k (o k) (ω o k))
                (Finset.mem_univ k0)]
        _ = ∑ o : Configuration b,
              (c k0 * (basisDelta (o k0) (h0 (ω o k0)) * R o) +
                ∑ x : Wire a k0, ∑ ov : Wire b k0,
                  B ov x * (basisDelta (o k0) (h_upd x ov (ω o k0)) * R o -
                            basisDelta (o k0) (h0 (ω o k0)) * R o)) := by
              refine Finset.sum_congr rfl fun o _ => ?_
              rw [hA_decomp (o k0) (ω o k0), add_mul, mul_assoc, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ov _ => ?_
              ring
        _ = (∑ o : Configuration b, c k0 * (basisDelta (o k0) (h0 (ω o k0)) * R o)) +
              ∑ o : Configuration b, ∑ x : Wire a k0, ∑ ov : Wire b k0,
                B ov x * (basisDelta (o k0) (h_upd x ov (ω o k0)) * R o -
                          basisDelta (o k0) (h0 (ω o k0)) * R o) := by
              rw [Finset.sum_add_distrib]
        _ = c k0 * (∑ o : Configuration b, basisDelta (o k0) (h0 (ω o k0)) * R o) +
              ∑ x : Wire a k0, ∑ ov : Wire b k0, B ov x *
                ((∑ o : Configuration b, basisDelta (o k0) (h_upd x ov (ω o k0)) * R o) -
                 (∑ o : Configuration b, basisDelta (o k0) (h0 (ω o k0)) * R o)) := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ov _ => ?_
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsplit]
    have hvanish : (∑ x : Wire a k0, ∑ ov : Wire b k0, B ov x *
        ((∑ o : Configuration b, basisDelta (o k0) (h_upd x ov (ω o k0)) * R o) -
         (∑ o : Configuration b, basisDelta (o k0) (h0 (ω o k0)) * R o))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun ov _ => ?_
      rw [heval (h_upd x ov), heval h0, sub_self, mul_zero]
    rw [hvanish, add_zero, heval h0]
    exact Finset.mul_prod_erase Finset.univ c (Finset.mem_univ k0)

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ a b ω hω
  classical
  have hP_pos : 0 < Fintype.card (Configuration a) := by
    have : Nonempty (Configuration a) := ⟨fun _ => 0⟩
    exact Fintype.card_pos
  have hF_pos : 0 < Fintype.card (Configuration b) := by
    have : Nonempty (Configuration b) := ⟨fun _ => 0⟩
    exact Fintype.card_pos
  let p : ℕ := Fintype.card (Configuration a) - 1
  let f : ℕ := Fintype.card (Configuration b) - 1
  have hp_eq : p + 1 = Fintype.card (Configuration a) := Nat.sub_add_cancel hP_pos
  have hf_eq : f + 1 = Fintype.card (Configuration b) := Nat.sub_add_cancel hF_pos
  let eP : Fin (p + 1) ≃ Configuration a :=
    (finCongr hp_eq).trans (Fintype.equivFin (Configuration a)).symm
  let eF : Fin (f + 1) ≃ Configuration b :=
    (finCongr hf_eq).trans (Fintype.equivFin (Configuration b)).symm
  let shiftEquiv : (Configuration b × Fin (p + 1)) ≃ (Configuration a × Fin (f + 1)) :=
    { toFun := fun ox => (fun k => ω ox.1 k + eP ox.2 k, eF.symm ox.1)
      invFun := fun iy => (eF iy.2, eP.symm (fun k => iy.1 k - ω (eF iy.2) k))
      left_inv := fun ⟨o, x⟩ => by
        ext k
        · simp
        · simp only [Equiv.apply_symm_apply, add_sub_cancel_left]
          have : eP.symm (eP x) = x := eP.symm_apply_apply x
          exact congrArg Fin.val this
      right_inv := fun ⟨i, y⟩ => by
        ext k
        · simp [add_sub_cancel]
        · simp }
  let U : GlobalUnitary a b (Fin (p + 1)) (Fin (f + 1)) :=
    fun iy ox => basisDelta iy (shiftEquiv ox)
  let zeroCfg : Configuration a := fun _ => 0
  let p0 : Fin (p + 1) := eP.symm zeroCfg
  let ψ : Fin (p + 1) → ℂ := fun x => basisDelta x p0
  refine ⟨p, f, U, ψ, ?_, ?_, ?_⟩
  · calc
      (∑ x : Fin (p + 1), star (ψ x) * ψ x)
          = ∑ x : Fin (p + 1), basisDelta x p0 * basisDelta x p0 := by
            simp_rw [ψ, star_basisDelta]
      _ = basisDelta p0 p0 := sum_basisDelta_mul p0 (fun x => basisDelta x p0)
      _ = 1 := basisDelta_self p0
  · refine ⟨isUnitaryMatrix_of_equiv shiftEquiv, ?_⟩
    intro r K hK px qx
    have hlinked : ∀ (l : Configuration r) (y : Fin (f + 1)) (x : Fin (p + 1)),
        linkedKraus U K l y x =
          ∏ k : Fin n, K k (l k) (eF y k) (ω (eF y) k + eP x k) := by
      intro l y x
      unfold linkedKraus
      have hU : ∀ (o : Configuration b) (i : Configuration a),
          U (i, y) (o, x) = basisDelta o (eF y) * basisDelta i (fun k => ω o k + eP x k) := by
        intro o i
        by_cases ho : o = eF y
        · subst ho
          by_cases hi : i = (fun k => ω (eF y) k + eP x k)
          · subst hi
            simp [U, shiftEquiv, basisDelta]
          · have hpair : (i, y) ≠ shiftEquiv (eF y, x) := by
              intro heq
              exact hi (congrArg Prod.fst heq)
            simp [U, basisDelta_ne hpair, basisDelta_ne hi, basisDelta_self]
        · have hpair : (i, y) ≠ shiftEquiv (o, x) := by
            intro heq
            have hy : y = eF.symm o := congrArg Prod.snd heq
            exact ho (by rw [hy, Equiv.apply_symm_apply])
          simp [U, basisDelta_ne hpair, basisDelta_ne ho]
      simp_rw [hU]
      calc
        (∑ o : Configuration b, ∑ i : Configuration a,
            basisDelta o (eF y) * basisDelta i (fun k => ω o k + eP x k) *
              ∏ k : Fin n, K k (l k) (o k) (i k))
            = ∑ o : Configuration b, basisDelta o (eF y) *
                (∑ i : Configuration a, basisDelta i (fun k => ω o k + eP x k) *
                  ∏ k : Fin n, K k (l k) (o k) (i k)) := by
              refine Finset.sum_congr rfl fun o _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ o : Configuration b, basisDelta o (eF y) *
              ∏ k : Fin n, K k (l k) (o k) (ω o k + eP x k) := by
              refine Finset.sum_congr rfl fun o _ => ?_
              rw [sum_basisDelta_mul (fun k => ω o k + eP x k)
                (fun i => ∏ k : Fin n, K k (l k) (o k) (i k))]
        _ = ∏ k : Fin n, K k (l k) (eF y k) (ω (eF y) k + eP x k) := by
              exact sum_basisDelta_mul (eF y)
                (fun o => ∏ k : Fin n, K k (l k) (o k) (ω o k + eP x k))
    simp_rw [hlinked]
    let A : (k : Fin n) → Wire b k → Wire a k → ℂ :=
      fun k ok ik => ∑ lk : Wire r k,
        star (K k lk ok (ik + eP px k)) * K k lk ok (ik + eP qx k)
    let c : Fin n → ℂ := fun k => basisDelta (eP px k) (eP qx k)
    have hA_col : ∀ (k : Fin n) (ik : Wire a k), (∑ ok : Wire b k, A k ok ik) = c k := by
      intro k ik
      calc
        (∑ ok : Wire b k, ∑ lk : Wire r k,
            star (K k lk ok (ik + eP px k)) * K k lk ok (ik + eP qx k))
            = ∑ lk : Wire r k, ∑ ok : Wire b k,
                star (K k lk ok (ik + eP px k)) * K k lk ok (ik + eP qx k) := Finset.sum_comm
        _ = basisDelta (ik + eP px k) (ik + eP qx k) := hK k (ik + eP px k) (ik + eP qx k)
        _ = basisDelta (eP px k) (eP qx k) := by
              by_cases h : eP px k = eP qx k
              · rw [h, basisDelta_self, basisDelta_self]
              · rw [basisDelta_ne h, basisDelta_ne (fun h' => h (add_left_cancel h'))]
    calc
      (∑ l : Configuration r, ∑ y : Fin (f + 1),
          star (∏ k : Fin n, K k (l k) (eF y k) (ω (eF y) k + eP px k)) *
            ∏ k : Fin n, K k (l k) (eF y k) (ω (eF y) k + eP qx k))
          = ∑ y : Fin (f + 1), ∑ l : Configuration r,
              ∏ k : Fin n, (star (K k (l k) (eF y k) (ω (eF y) k + eP px k)) *
                K k (l k) (eF y k) (ω (eF y) k + eP qx k)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
            rw [star_prod, ← Finset.prod_mul_distrib]
      _ = ∑ o : Configuration b, ∑ l : Configuration r,
            ∏ k : Fin n, (star (K k (l k) (o k) (ω o k + eP px k)) *
              K k (l k) (o k) (ω o k + eP qx k)) := by
            exact Fintype.sum_equiv eF _
              (fun o => ∑ l : Configuration r,
                ∏ k : Fin n, (star (K k (l k) (o k) (ω o k + eP px k)) *
                  K k (l k) (o k) (ω o k + eP qx k))) (fun _ => rfl)
      _ = ∑ o : Configuration b, ∏ k : Fin n, A k (o k) (ω o k) := by
            refine Finset.sum_congr rfl fun o _ => ?_
            exact (Fintype.prod_sum (fun k lk =>
              star (K k lk (o k) (ω o k + eP px k)) *
                K k lk (o k) (ω o k + eP qx k))).symm
      _ = ∏ k : Fin n, c k := by
            exact process_sum_multilinear hω n (le_refl n) A c
              (fun k _ ik => hA_col k ik)
              (fun k hk => (Nat.not_le_of_lt k.isLt hk).elim)
      _ = basisDelta (eP px) (eP qx) := prod_basisDelta_pi (eP px) (eP qx)
      _ = basisDelta px qx := by
            by_cases h : px = qx
            · subst h; rw [basisDelta_self, basisDelta_self]
            · rw [basisDelta_ne h, basisDelta_ne (fun h' => h (eP.injective h'))]
  · ext x y
    unfold reducedProcessMatrix classicalProcessMatrix
    have hvec : ∀ (z : ProcessIndex a b) (yf : Fin (f + 1)),
        (∑ px : Fin (p + 1), U (z.2, yf) (z.1, px) * ψ px) =
          basisDelta z.1 (eF yf) * basisDelta z.2 (ω z.1) := by
      intro z yf
      calc
        (∑ px : Fin (p + 1), U (z.2, yf) (z.1, px) * basisDelta px p0)
            = U (z.2, yf) (z.1, p0) := sum_mul_basisDelta p0 (fun px => U (z.2, yf) (z.1, px))
        _ = basisDelta z.1 (eF yf) * basisDelta z.2 (ω z.1) := by
              have hp0 : eP p0 = zeroCfg := Equiv.apply_symm_apply eP zeroCfg
              have hshift : shiftEquiv (z.1, p0) = (ω z.1, eF.symm z.1) := by
                ext k
                · simp [shiftEquiv, hp0, zeroCfg]
                · simp [shiftEquiv]
              simp only [U, hshift]
              by_cases ho : z.1 = eF yf
              · rw [ho, Equiv.symm_apply_apply]
                by_cases hi : z.2 = ω (eF yf)
                · rw [hi]; simp [basisDelta]
                · have hne : (z.2, yf) ≠ (ω (eF yf), yf) := fun h => hi (congrArg Prod.fst h)
                  simp [basisDelta_ne hne, basisDelta_ne hi, basisDelta_self]
              · have hne : (z.2, yf) ≠ (ω z.1, eF.symm z.1) := by
                  intro h
                  have hy : yf = eF.symm z.1 := congrArg Prod.snd h
                  exact ho (by rw [hy, Equiv.apply_symm_apply])
                simp [basisDelta_ne hne, basisDelta_ne ho]
    simp_rw [hvec]
    calc
      (∑ yf : Fin (f + 1),
          (basisDelta x.1 (eF yf) * basisDelta x.2 (ω x.1)) *
            star (basisDelta y.1 (eF yf) * basisDelta y.2 (ω y.1)))
          = ∑ o : Configuration b,
              (basisDelta x.1 o * basisDelta x.2 (ω x.1)) *
                (basisDelta y.1 o * basisDelta y.2 (ω y.1)) := by
            simp_rw [star_mul, star_basisDelta, mul_comm (basisDelta y.2 (ω y.1))]
            exact Fintype.sum_equiv eF _
              (fun o => (basisDelta x.1 o * basisDelta x.2 (ω x.1)) *
                (basisDelta y.1 o * basisDelta y.2 (ω y.1))) (fun _ => rfl)
      _ = ∑ o : Configuration b,
            basisDelta x.1 o * (basisDelta x.2 (ω x.1) *
              (basisDelta y.1 o * basisDelta y.2 (ω y.1))) := by
            refine Finset.sum_congr rfl fun o _ => by ring
      _ = basisDelta x.2 (ω x.1) * (basisDelta y.1 x.1 * basisDelta y.2 (ω y.1)) :=
            sum_basisDelta_mul' x.1
              (fun o => basisDelta x.2 (ω x.1) * (basisDelta y.1 o * basisDelta y.2 (ω y.1)))
      _ = basisDelta x y * basisDelta x.2 (ω x.1) := by
            by_cases hxy : x = y
            · subst hxy
              rw [basisDelta_self, basisDelta_self, one_mul]
              by_cases h2 : x.2 = ω x.1
              · rw [h2, basisDelta_self, mul_one]
              · rw [basisDelta_ne h2, mul_zero]
            · rw [basisDelta_ne hxy, zero_mul]
              by_cases h1 : y.1 = x.1
              · have h2 : x.2 ≠ y.2 := fun h2eq => hxy (Prod.ext h1.symm h2eq)
                by_cases hx2 : x.2 = ω x.1
                · have hy2 : y.2 ≠ ω y.1 := by
                    rw [h1, ← hx2]
                    exact Ne.symm h2
                  rw [basisDelta_ne hy2, mul_zero, mul_zero]
                · rw [basisDelta_ne hx2, zero_mul]
              · rw [basisDelta_ne h1, zero_mul, mul_zero]
