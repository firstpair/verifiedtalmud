import VerifiedTalmud.Catalog
/-! 10a:11. The flag records that the teacher has gone into exile. Suppose protection by Torah would mean the teacher needs no exile. Then the first statement would have no case. -/
namespace Talmud.TeacherExileAcademy
open Catalog

def words : List String := ["א\"ר", "יוחנן", "הרב", "שגלה", "מגלין", "ישיבתו", "עמו", "איני", "והא", "א\"ר", "יוחנן", "מנין", "לדברי", "תורה", "שהן", "קולטין", "שנאמר", "(דברים", "ד,", "מג)", "את", "בצר", "במדבר", "וגו'", "[וכתיב", "בתריה]", "(דברים", "ד,", "מד)", "וזאת", "התורה"]

abbrev academyMoves (teacherExiled : Bool) := teacherExiled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 5 = ["הרב", "שגלה", "מגלין", "ישיבתו", "עמו"]) ∧
    (academyMoves t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["מנין", "לדברי", "תורה", "שהן", "קולטין"]) ∧
    ((p = true → t = false) → p = true → academyMoves t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.TeacherExileAcademy
