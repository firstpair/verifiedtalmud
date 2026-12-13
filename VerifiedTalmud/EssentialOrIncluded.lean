import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 20b:10-12. Abaye’s initial answer identifies indispensable elements in both rites. The minority example motivates replacing necessity by inclusion.
MODEL: Formalize the initial test and compare it with the proposed revision for a single component.
-/
namespace Talmud.EssentialOrIncluded
open Catalog

def test (v : Person) (essential required : Prop) := v=«abaye» ∧ (essential ↔ required)

theorem criterion (e i r : Prop) (h : e → i) :
    (¬test «abaye» e r ∧ (i ↔ r)) ↔ ¬e ∧ i ∧ r := by
  simp [test] at * <;> grind

theorem boundary (e i r : Prop) (h : e → i) :
    (test «abaye» e r ∧ ¬(i ↔ r)) ↔ ¬e ∧ i ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.EssentialOrIncluded
