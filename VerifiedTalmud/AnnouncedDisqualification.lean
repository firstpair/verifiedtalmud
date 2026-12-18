import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 26b:11-12. Rabbi Elazar adopts Rabbi Yehuda’s occupational restriction and reports the court proclamation requirement.
MODEL: Restrict to the common cases in these reports and exclude the later shepherd controversy.
-/
namespace Talmud.AnnouncedDisqualification
open Catalog

def test (v : Person) (otherWork announced : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬otherWork ∨ v=«rabbi-elazar-b-pedat» ∧ ¬otherWork ∧ announced

def attribution11 : List String := ["אמר", "ר'", "יהודה", "אימתי:", "א\"ר", "אבהו", "א\"ר", "אלעזר", "הלכה", "כרבי", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution11.drop 4).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem criterion (o a : Prop) :
    (participant «rabbi-abahu» = true) ∧
    (test «rabbi-yehudah-b-ilai» o a ∧ ¬test «rabbi-elazar-b-pedat» o a ↔ ¬o ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (o a : Prop) :
    (participant «rabbi-abahu» = true) ∧
    (test «rabbi-elazar-b-pedat» o a ↔ test «rabbi-yehudah-b-ilai» o a ∧ test «rabbi-elazar-b-pedat» False a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.AnnouncedDisqualification
