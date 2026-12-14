import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 93a:6. Rava sends the wall objection via Shemaya bar Zeira. Abaye explains the perimeter by two allowances and a minimum middle space at 93a:7–10.
MODEL: Use the twelve-cubit perimeter opinion, integral widths, with independent four-cubit strips. Compare the apparent prohibition and the residual-space explanation.
-/
namespace Talmud.PerimeterLogic
open Catalog

def middle (v : Person) (n : Nat) := v = «abaye» ∧ 4 ≤ n-4-4

def objection (author messenger : Person) (n : Nat) :=
  author = «rava» ∧ messenger = «rav-shemaya-b-zeeira» ∧ 4 < n ∧ n < 12

theorem threshold (n : Nat) : middle «abaye» n ↔ 12 ≤ n := by
  simp [middle]
  omega

theorem interval (n : Nat) :
    objection «rava» «rav-shemaya-b-zeeira» n ↔ 4 < n ∧ ¬ middle «abaye» n := by
  simp [objection,threshold]

theorem repair (n : Nat) :
    (objection «rava» «rav-shemaya-b-zeeira» n ∧ middle «abaye» (n+1)) ↔ n = 11 := by
  simp [objection,threshold]
  omega

def edge (v : Person) (left right : Bool) :=
  v = «abaye» ∧ left ≠ right

def fillsGap (v : Person) (left right : Bool) :=
  v = «rabbah-b-rav-chanan» ∧ left = true ∧ right = false

theorem roofCountermodel (l r : Bool) (h : fillsGap «rabbah-b-rav-chanan» l r) :
    edge «abaye» l r ∧ ¬ edge «abaye» l true := by
  rw [h.2.1,h.2.2]
  simp [edge]

end Talmud.PerimeterLogic
