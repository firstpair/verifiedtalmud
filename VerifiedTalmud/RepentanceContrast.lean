import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 102b:20. Rabbi Yoḥanan reports a common verse and one reading contrasting Manasseh’s repentance with the people’s failure.
MODEL: Distinguish an example ignored from general failure to repent. The alternative reading continues on the next page.
-/
namespace Talmud.RepentanceContrast
open Catalog

def test (v : Person) (king people contrast : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬people ∧ (contrast → king)

def attribution20 : List String := ["רבי", "יהודה", "אומר", "מנשה", "יש", "לו", "חלק", "לעוה\"ב", "שנאמר", "(דברי", "הימים", "ב", "לג,", "יג)", "ויתפלל", "מנשה", "אל", "ה'", "ויעתר", "לו", "וכו':", "א\"ר", "יוחנן", "ושניהם", "מקרא", "אחד", "דרשו", "שנאמר", "(ירמיהו", "טו,", "ד)", "ונתתים", "לזעוה", "לכל", "ממלכות", "הארץ", "בגלל", "מנשה", "בן", "יחזקיהו", "מר", "סבר", "בגלל", "מנשה", "שעשה", "תשובה", "ואינהו", "לא", "עבוד", "ומר", "סבר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution20.drop 0).take 2 = ["רבי", "יהודה"]) else
  if p = «menasseh-(king-of-judah)» then decide ((attribution20.drop 3).take 3 = ["מנשה", "יש", "לו"]) else
  if p = «jeremiah» then decide ((attribution20.drop 28).take 1 = ["(ירמיהו"]) else
  if p = «hezekiah» then decide ((attribution20.drop 39).take 1 = ["יחזקיהו"]) else
  false

theorem criterion (k p : Prop) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «menasseh-(king-of-judah)» = true ∧
     participant «jeremiah» = true ∧
     participant «hezekiah» = true) ∧
    (test «rabbi-yochanan-b-napacha» k p False ∧ ¬test «rabbi-yochanan-b-napacha» k p True ↔ ¬p ∧ ¬k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (k p : Prop) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «menasseh-(king-of-judah)» = true ∧
     participant «jeremiah» = true ∧
     participant «hezekiah» = true) ∧
    (test «rabbi-yochanan-b-napacha» k p True ∨ test «rabbi-yochanan-b-napacha» p k True ↔ (k ↔ ¬p)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RepentanceContrast
