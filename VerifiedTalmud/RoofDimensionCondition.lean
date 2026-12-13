import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 3:3:6-7. Eleazar places the case on a roof surrounded by courtyard airspace. Abin adds the house analogy requiring four by four.
MODEL: Keep the described location fixed and model the further dimensional condition for an axis-aligned rectangle in cubits. No sufficiency beyond dimensions claimed.
-/
namespace Talmud.RoofDimensionCondition
open Catalog

def test (v : Person) (width length : Nat) := v=«rabbi-elazar-b-pedat» ∧ 4≤width ∧ 4≤length

theorem criterion (w l : Nat) :
    test «rabbi-elazar-b-pedat» w l ↔ 4≤min w l := by
  simp [test] at * <;> grind

theorem boundary (w l k : Nat) (_h : ¬test «rabbi-elazar-b-pedat» w l) :
    test «rabbi-elazar-b-pedat» (w+k) (l+k) ↔ max (4-w) (4-l)≤k := by
  simp [test] at * <;> grind

end Talmud.RoofDimensionCondition
