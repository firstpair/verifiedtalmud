import VerifiedTalmud.Catalog
/-! 87b:7. Assume the loss is accidental and occurs while the vessel is held. The proposed inspection explanation additionally needs the purpose of examination. The predicate tests whether the facts match the reported rule, leaving other grounds of liability open. -/
namespace Talmud.HoshayaInspectionLiability
open Catalog

def words : List String := ["אמר", "רב", "הושעיא", "הכא", "בבעל", "הבית", "מוכר", "צלוחיות", "עסקינן", "וכגון", "שנטלה", "חנווני", "על", "מנת", "לבקרה", "וכדשמואל", "דאמר", "שמואל", "הנוטל", "כלי", "מן", "האומן", "על", "מנת", "לבקרו", "ונאנס", "בידו", "חייב"]

abbrev inspectionCase (inspection inHand accident : Bool) := inspection && inHand && accident

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 1 = ["הושעיא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["שמואל"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הושעיא"] ∧
     (words.drop 10).take 5 = ["שנטלה", "חנווני", "על", "מנת", "לבקרה"] ∧
     (words.drop 15).take 1 = ["וכדשמואל"]) ∧
    (inspectionCase i true true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (h a : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 10 = ["הנוטל", "כלי", "מן", "האומן", "על", "מנת", "לבקרו", "ונאנס", "בידו", "חייב"]) ∧
    (inspectionCase true h a = false ↔ h = false ∨ a = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.HoshayaInspectionLiability
