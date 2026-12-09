import Mathlib

open scoped BigOperators

variable {n : ℕ}

abbrev Wire (d : Fin n → ℕ) (k : Fin n) := Fin (d k + 1)
abbrev Configuration (d : Fin n → ℕ) := (k : Fin n) → Wire d k
abbrev ProcessIndex (a b : Fin n → ℕ) := Configuration b × Configuration a

def IsProcessFunction {a b : Fin n → ℕ} (ω : Configuration b → Configuration a) : Prop :=
  ∀ h : (k : Fin n) → Wire a k → Wire b k,
    ∃! i : Configuration a, ω (fun k => h k (i k)) = i

noncomputable def basisDelta {X : Type} (x y : X) : ℂ := by
  classical
  exact if x = y then 1 else 0

/-- The CJ matrix of the deterministic classical process, in output-input order. -/
noncomputable def classicalProcessMatrix {a b : Fin n → ℕ}
    (ω : Configuration b → Configuration a) : Matrix (ProcessIndex a b) (ProcessIndex a b) ℂ :=
  fun x y => basisDelta x y * basisDelta x.2 (ω x.1)

def IsUnitaryMatrix {X Y : Type} [Fintype X] [Fintype Y] (U : Matrix Y X ℂ) : Prop :=
  (∀ x x', ∑ y, star (U y x) * U y x' = basisDelta x x') ∧
  (∀ y y', ∑ x, U y x * star (U y' x) = basisDelta y y')

abbrev GlobalUnitary (a b : Fin n → ℕ) (P F : Type) :=
  Matrix (Configuration a × F) (Configuration b × P) ℂ

/-- Finite Kraus families describe the local completely positive maps. -/
abbrev LocalKraus (a b r : Fin n → ℕ) :=
  (k : Fin n) → Wire r k → Matrix (Wire b k) (Wire a k) ℂ

def IsTracePreservingFamily {a b r : Fin n → ℕ} (K : LocalKraus a b r) : Prop :=
  ∀ k i j, ∑ l, ∑ o, star (K k l o i) * K k l o j = basisDelta i j

/-- Kraus matrix of the induced source-to-sink map for a joint Kraus index.
    Its outer products give the positive linked CJ matrix of Eq. (A3). -/
noncomputable def linkedKraus {a b r : Fin n → ℕ} {P F : Type}
    (U : GlobalUnitary a b P F) (K : LocalKraus a b r) (l : Configuration r) :
    Matrix F P ℂ :=
  fun f p => ∑ o : Configuration b, ∑ i : Configuration a,
    U (i, f) (o, p) * ∏ k, K k (l k) (o k) (i k)

/-- Eq. (A4), written as Kraus completeness for every product of local CPTP maps. -/
def IsValidUnitaryProcess {a b : Fin n → ℕ} {P F : Type} [Fintype P] [Fintype F]
    (U : GlobalUnitary a b P F) : Prop :=
  IsUnitaryMatrix U ∧
    ∀ (r : Fin n → ℕ) (K : LocalKraus a b r), IsTracePreservingFamily K →
      ∀ p q, ∑ l : Configuration r, ∑ f : F,
        star (linkedKraus U K l f p) * linkedKraus U K l f q = basisDelta p q

/-- The reduced CJ matrix after feeding the unit vector ψ to the source and tracing the sink. -/
noncomputable def reducedProcessMatrix {a b : Fin n → ℕ} {P F : Type}
    [Fintype P] [Fintype F] (U : GlobalUnitary a b P F) (ψ : P → ℂ) :
    Matrix (ProcessIndex a b) (ProcessIndex a b) ℂ :=
  fun x y => ∑ f : F,
    (∑ p : P, U (x.2, f) (x.1, p) * ψ p) *
      star (∑ p : P, U (y.2, f) (y.1, p) * ψ p)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (a b : Fin n → ℕ) (ω : Configuration b → Configuration a),
      IsProcessFunction ω →
      ∃ (p f : ℕ) (U : GlobalUnitary a b (Fin (p + 1)) (Fin (f + 1)))
        (ψ : Fin (p + 1) → ℂ),
        (∑ x, star (ψ x) * ψ x) = 1 ∧
          IsValidUnitaryProcess U ∧ reducedProcessMatrix U ψ = classicalProcessMatrix ω
