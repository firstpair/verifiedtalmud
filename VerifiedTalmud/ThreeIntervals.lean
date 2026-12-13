import VerifiedTalmud.Catalog
/-! 7b:3. Compare only the two explicit three-interval formulations as applied to a first sighting. -/
namespace Talmud.ThreeIntervals
open Catalog

def limited (p : Person) (expecting nursing : Bool) (n : Nat) :=
  3 ≤ n ∧ (p = «rabbi-eliezer-b-hyrcanus» ∨ expecting = true ∨ nursing = true)
theorem split (a b : Bool) (n : Nat) :
    (limited «rabbi-eliezer-b-hyrcanus» a b n ∧ ¬ limited «rabbi-yose-b-chalafta» a b n) ↔ 3 ≤ n ∧ a = false ∧ b = false := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  cases a <;> cases b <;> simp [limited,h]
theorem step (a b : Bool) (n : Nat) :
    (¬ limited «rabbi-yose-b-chalafta» a b n ∧ limited «rabbi-yose-b-chalafta» a b (n+1)) ↔ n = 2 ∧ (a || b) = true := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  cases a <;> cases b <;> simp [limited,h] <;> omega

end Talmud.ThreeIntervals
