import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 1:1:6. Rabbi Elazar addresses sowing ownerless land. Rabbi Yonah’s formulation includes acquiring the ground and its growth.
MODEL: Compare the apparent scope of the two phrasings without claiming a legal dispute.
-/
namespace Talmud.FieldAndGrowthAcquisition
open Catalog

def test (v : Person) (s f g : Prop) := v=«rabbi-elazar-b-pedat» ∧ s ∨ v=«rabbi-yonah» ∧ s ∧ f ∧ g

theorem criterion (s f g : Prop) :
    test «rabbi-elazar-b-pedat» s f g ∧ ¬test «rabbi-yonah» s f g ↔ s ∧ (¬f ∨ ¬g) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yonah»] at * <;> grind

theorem boundary (s f : Prop) :
    test «rabbi-yonah» s f True ∧ ¬test «rabbi-yonah» s f False ↔ s ∧ f := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yonah»] at * <;> grind

end Talmud.FieldAndGrowthAcquisition
