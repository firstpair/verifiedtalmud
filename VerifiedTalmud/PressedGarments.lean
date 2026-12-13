import VerifiedTalmud.Catalog
/-! 23a:8. DISPUTE During the thirty days of mourning, compare garments coming from the press. -/
namespace Talmud.PressedGarments
open Catalog

def barred (p : Option Person) (fresh white : Bool) :=
  p = none ∨ (fresh = true ∧ (p = some «rabi» ∨ (p = some «rabbi-elazar-b-shimon» ∧ white = true)))

theorem split (n w : Bool) :
    (barred (some «rabi») n w ∧ ¬ barred (some «rabbi-elazar-b-shimon») n w) ↔ n = true ∧ w = false := by
  cases n <;> cases w <;> simp [barred,show «rabbi-elazar-b-shimon» ≠ «rabi» by decide]

theorem both (n w : Bool) :
    (barred none n w ∧ ¬ barred (some «rabi») n w ∧ ¬ barred (some «rabbi-elazar-b-shimon») n w) ↔ n = false := by
  cases n <;> cases w <;> simp [barred]

end Talmud.PressedGarments
