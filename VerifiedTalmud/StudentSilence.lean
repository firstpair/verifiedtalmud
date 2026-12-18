import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StudentSilence
open Catalog
set_option autoImplicit false

def scope (p : Person) (a b : Prop) := p=«rabbi-yehoshua-b-korha» ∧ (a ∧ b)

def attribution13 : List String := ["ר'", "יהושע", "בן", "קרחה", "אומר", "מניין", "לתלמיד", "שיושב", "לפני", "רבו", "וראה", "זכות", "לעני", "וחובה", "לעשיר", "מניין", "שלא", "ישתוק", "שנאמר", "לא", "תגורו", "מפני", "איש", "רבי", "חנין", "אומר", "לא", "תכניס", "דבריך", "מפני", "איש", "ויהו", "עדים", "יודעים", "את", "מי", "הן", "מעידין", "ולפני", "מי", "הן", "מעידין", "ומי", "עתיד", "ליפרע", "מהן", "שנא'", "(דברים", "יט,", "יז)", "ועמדו", "שני", "האנשים", "אשר", "להם", "הריב", "לפני", "ה'"]

def participant (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((attribution13.drop 23).take 2 = ["רבי", "חנין"]) else
  false

theorem secure (a b : Prop) (h : scope «rabbi-yehoshua-b-korha» a b) : (participant «rebbi-hanin» = true) ∧
    ((a ∨ b) ∧ ¬(¬a ∨ ¬b)) := by
  refine ⟨by decide, ?_⟩
  unfold scope at *
  grind

theorem wider (a b : Prop) : (participant «rebbi-hanin» = true) ∧
    (((a ∨ b) ∧ ¬scope «rabbi-yehoshua-b-korha» a b) ↔ ((a ∧ ¬b) ∨ (b ∧ ¬a))) := by
  refine ⟨by decide, ?_⟩
  unfold scope at *
  grind

end Talmud.StudentSilence
