import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 23a:6. Rava contrasts bringing an offering with repentance and bringing one without repentance.
MODEL: Condition on a transgression. Compare a requirement of both responses with a proposed test using the offering alone.
-/
namespace Talmud.OfferingAndRepentance
open Catalog

def test (v : Person) (b o r : Prop) := v=«rava» ∧ (o ∧ (b → r))

theorem criterion (o r : Prop) :
    test «rava» False o r ∧ ¬test «rava» True o r ↔ o ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (b o : Prop) :
    test «rava» b o True ∧ ¬test «rava» b o False ↔ b ∧ o := by
  simp [test] at * <;> grind

end Talmud.OfferingAndRepentance
