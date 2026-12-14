import VerifiedTalmud.Catalog
/-! 86b:13–14. A flag is true when the authority rules that she never has to leave the marriage. The paragraph reports the same words for both. Add the father’s ruling as a third flag. Agreement between neighbours in the chain of reports carries across it. -/
namespace Talmud.NeverLeaveReports
open Catalog

def paragraph13 : List String := ["לוי", "אמר", "לעולם", "לא", "תצא", "וכן", "אמר", "ר'", "יוחנן", "לעולם", "לא", "תצא"]
def paragraph14 : List String := ["וכן", "אמר", "להו", "ר'", "יוחנן", "לבני", "ר'", "חלפתא", "דמן", "הונא", "הכי", "אמר", "אבוכון", "לעולם", "לא", "תצא", "וקרצית", "שבעמיר", "אינה", "פוסלת", "במי", "חטאת"]

def words : List String := paragraph13 ++ paragraph14
abbrev sameRuling (a b : Bool) := a == b

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 1 = ["לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 12 = ["לוי", "אמר", "לעולם", "לא", "תצא", "וכן", "אמר", "ר'", "יוחנן", "לעולם", "לא", "תצא"]) ∧
    (sameRuling a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 6 = ["הכי", "אמר", "אבוכון", "לעולם", "לא", "תצא"]) ∧
    ((sameRuling a b = true ∧ sameRuling b c = true) → sameRuling a c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.NeverLeaveReports
