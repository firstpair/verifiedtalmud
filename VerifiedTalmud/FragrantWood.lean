import VerifiedTalmud.Catalog
/-! 33b:7–8. DISPUTE Compare grades for breaking a hard twig for use as an implement or for fragrance. Zero denotes permission, one a rabbinic prohibition and two the stricter liability. -/
namespace Talmud.FragrantWood
open Catalog

def level (view : Option Person) (tool : Bool) : Nat :=
  (if view = some «rabbi-eliezer-b-hyrcanus» then 1 else 0) + (if tool then 1 else 0)

theorem shift (t : Bool) : level (some «rabbi-eliezer-b-hyrcanus») t = level none t + 1 := by
  cases t <;> decide

theorem sameLevel (a b : Bool) :
    level (some «rabbi-eliezer-b-hyrcanus») a = level none b ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> decide

theorem classify (p : Option Person) (h : p = some «rabbi-eliezer-b-hyrcanus» ∨ p = none) (t : Bool) :
    level p t = 1 ↔ (p = some «rabbi-eliezer-b-hyrcanus» ↔ t = false) := by
  rcases h with rfl|rfl <;> cases t <;> decide

end Talmud.FragrantWood
