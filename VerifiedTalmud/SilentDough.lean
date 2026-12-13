import VerifiedTalmud.Catalog

namespace Talmud.SilentDough
open Catalog

/- SOURCE: Jerusalem Pesachim 3:2:1,6.
MODELING: The cooled dough lacks an observable indication.
Treat the comparison sample as decisive when available, and the duration
of a four-mil walk as a fallback only. Compare inclusive and strict
endpoints since the supplied wording does not resolve equality. -/

def clockRule (via : Person) (pace elapsed : Nat) :=
  via = «rebbi-ulla-of-caesarea» ∧ 4*pace ≤ elapsed

def test (via : Person) (sample : Option Bool) (pace elapsed : Nat) :=
  match sample with
  | none => clockRule via pace elapsed
  | some b => b = true

theorem paceWindow (low high t : Nat) (h : low ≤ high) :
    (∃ a b, low ≤ a ∧ a ≤ high ∧ low ≤ b ∧ b ≤ high ∧
      clockRule «rebbi-ulla-of-caesarea» a t ∧ ¬ clockRule «rebbi-ulla-of-caesarea» b t) ↔
      4*low ≤ t ∧ t < 4*high := by
  constructor
  · rintro ⟨a,b,k⟩
    simp [clockRule] at k
    omega
  · intro k
    exact ⟨low,high,by simp [clockRule]; omega⟩

theorem endpoint (pace t : Nat) :
    (clockRule «rebbi-ulla-of-caesarea» pace t ∧ ¬ 4*pace < t) ↔ t = 4*pace := by
  simp [clockRule]
  omega

theorem comparisonOverrides (sample : Option Bool) (p : Nat) (hp : 0 < p) :
    (∀ a b, test «rebbi-ulla-of-caesarea» sample p a ↔
      test «rebbi-ulla-of-caesarea» sample p b) ↔ sample ≠ none := by
  cases sample with
  | some b => simp [test]
  | none =>
    constructor
    · intro h
      have k := h 0 (4*p)
      simp [test,clockRule] at k
      omega
    · simp

theorem noFixedDuration (p t : Nat) :
    ¬ ∀ s, test «rebbi-ulla-of-caesarea» s p t ↔
      clockRule «rebbi-ulla-of-caesarea» p t := by
  intro h
  have a := h (some true)
  have b := h (some false)
  simp [test] at a b
  exact b a

theorem positiveComparison (p t : Nat) :
    (test «rebbi-ulla-of-caesarea» (some true) p t ∧
      ¬ test «rebbi-ulla-of-caesarea» none p t) ↔ t < 4*p := by
  simp [test,clockRule]

end Talmud.SilentDough
