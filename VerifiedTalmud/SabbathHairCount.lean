import VerifiedTalmud.Catalog
/-! 20b:4–5. EXCEPTION Selecting white hairs among dark ones removes the ordinary difference in minimum counts. -/
namespace Talmud.SabbathHairCount
open Catalog

def liable (p : Option Person) (selecting : Bool) (n : Nat) :=
  (if p = some «rabbi-eliezer-b-hyrcanus» ∨ selecting = true then 1 else 2) ≤ n

theorem contrast (s : Bool) (n : Nat) :
    (liable (some «rabbi-eliezer-b-hyrcanus») s n ∧ ¬ liable none s n) ↔ s = false ∧ n = 1 := by
  cases s <;> simp [liable] <;> omega

theorem selection (n : Nat) : liable none true n ↔ liable (some «rabbi-eliezer-b-hyrcanus») false n := by
  simp [liable]

end Talmud.SabbathHairCount
