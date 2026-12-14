import VerifiedTalmud.Catalog
/-! 15a:5–7. The first flag says the blood moved toward the altar, so that the movement counts as conveying; the second says it was carried by walking. Conveying toward the altar without walking disqualifies the offering for good, whatever happens next. The mishna that calls gathered spilled blood fit speaks of blood that ran outward, away from the altar. Such a spill is no conveying at all, so it does not disqualify, and Ulla’s ruling stands. -/
namespace Talmud.ConveyingNotByFootUlla
open Catalog

def paragraph5 : List String := ["איתמר", "אמר", "עולא", "אמר", "ר'", "יוחנן", "הולכה", "שלא", "ברגל", "פסולה", "אלמא", "לא", "אפשר", "לתקונה"]
def paragraph6 : List String := ["איתיביה", "רב", "נחמן", "לעולא", "נשפך", "מן", "הכלי", "על", "הרצפה", "ואספו", "כשר"]
def paragraph7 : List String := ["הכא", "במאי", "עסקינן", "כשיצא", "לחוץ"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev fitOffering (towardAltar byFoot : Bool) : Bool := !towardAltar || byFoot

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 4 = ["עולא", "אמר", "ר'", "יוחנן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 4 = ["איתיביה", "רב", "נחמן", "לעולא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 8 = ["הולכה", "שלא", "ברגל", "פסולה", "אלמא", "לא", "אפשר", "לתקונה"]) ∧
    (fitOffering true false = false ∧ fitOffering t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 5 = ["הכא", "במאי", "עסקינן", "כשיצא", "לחוץ"]) ∧
    (fitOffering false false = true ∧ fitOffering true false ≠ fitOffering false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConveyingNotByFootUlla
