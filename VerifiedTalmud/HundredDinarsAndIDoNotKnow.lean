import VerifiedTalmud.Catalog
/-! 118a:10. The flags mark a certain claim and an uncertain defendant. The duty arises only from such a pair. Same flags. He must pay only if he wishes to fulfil his duty in the eyes of Heaven. -/
namespace Talmud.HundredDinarsAndIDoNotKnow
open Catalog

def words : List String := ["איתמר", "נמי", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "האומר", "לחבירו", "מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע", "חייב", "בבא", "לצאת", "ידי", "שמים:"]

abbrev heavenlyDuty (claimCertain defendantUnsure : Bool) : Bool := claimCertain && defendantUnsure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 3).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c u : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["מנה", "לי", "בידך", "והלה", "אומר", "איני", "יודע"]) ∧
    (heavenlyDuty c u = true → c = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["חייב", "בבא", "לצאת", "ידי"]) ∧
    (heavenlyDuty true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HundredDinarsAndIDoNotKnow
