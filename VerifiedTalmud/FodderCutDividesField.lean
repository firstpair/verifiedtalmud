import VerifiedTalmud.Catalog
/-! 71b:4–5. The flags record cutting for fodder and plowing afterwards. A true flag marks cutting for fodder, which on this view is not reaping. -/
namespace Talmud.FodderCutDividesField
open Catalog

def paragraph4 : List String := ["וקוצר", "לשחת", "מפסיק", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "אין", "מפסיק", "אלא", "אם", "כן", "חרש"]
def paragraph5 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "ר'", "מאיר", "בשיטת", "ר'", "שמעון", "אמרה", "דאמר", "יקצור", "ויאכיל", "אף", "משהביאה", "שליש", "אלמא", "קסבר", "כל", "לשחת", "לאו", "קצירה", "היא"]

def words : List String := paragraph4 ++ paragraph5
abbrev meirDivides (fodderCut _plowed : Bool) := fodderCut
abbrev sagesDivide (fodderCut plowed : Bool) := fodderCut && plowed
abbrev isHarvest (forFodder : Bool) := !forFodder

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["מאיר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 15).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 26).take 2 = ["שמעון", "אמרה"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 8 = ["וחכמים", "אומרים", "אין", "מפסיק", "אלא", "אם", "כן", "חרש"]) ∧
    (meirDivides c p ≠ sagesDivide c p ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 5 = ["כל", "לשחת", "לאו", "קצירה", "היא"]) ∧
    (isHarvest f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FodderCutDividesField
