import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 26b:11-12. Rabbi Elazar adopts Rabbi Yehuda’s occupational restriction and reports the court proclamation requirement.
MODEL: Restrict to the common cases in these reports and exclude the later shepherd controversy.
-/
namespace Talmud.AnnouncedDisqualification
open Catalog

def test (v : Person) (otherWork announced : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬otherWork ∨ v=«rabbi-elazar-b-pedat» ∧ ¬otherWork ∧ announced

theorem criterion (o a : Prop) :
    test «rabbi-yehudah-b-ilai» o a ∧ ¬test «rabbi-elazar-b-pedat» o a ↔ ¬o ∧ ¬a := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (o a : Prop) :
    test «rabbi-elazar-b-pedat» o a ↔ test «rabbi-yehudah-b-ilai» o a ∧ test «rabbi-elazar-b-pedat» False a := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.AnnouncedDisqualification
