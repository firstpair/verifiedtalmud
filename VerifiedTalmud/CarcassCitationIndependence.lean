import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 10b:23-24. The argument explains why a rule restricted to unusual or indirect cases would miss the common direct case and a property-only rule would miss personal action.
MODEL: Test rival restrictions against an ordinary direct property case and a bodily action case separately. Let u and p impose the respective restrictions, a and b require coverage of the counterexamples.
-/
namespace Talmud.CarcassCitationIndependence
open Catalog

def test (u p a b : Prop) := (a → ¬u) ∧ (b → ¬p)

theorem criterion (u p : Prop) :
    test u p True True ↔ ¬u ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test True False a b ∧ ¬test False True a b ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

end Talmud.CarcassCitationIndependence
