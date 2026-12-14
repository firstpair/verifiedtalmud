import VerifiedTalmud.Catalog
/-! 31a:27–28. The flags mark Rabbi’s view that a note is acquired by delivery alone and the woman’s power to burn it. On Rabbi’s view she owns the note and is believed. She could have burned the note, so she is believed whatever one holds about delivery. -/
namespace Talmud.SheCouldHaveBurnedIt
open Catalog

def paragraph27 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "כמאן", "כרבי", "דאמר", "אותיות", "נקנות", "במסירה"]
def paragraph28 : List String := ["אמר", "ליה", "שאני", "הכא", "דאי", "בעיא", "קלתיה"]

def words : List String := paragraph27 ++ paragraph28
abbrev believed (lettersByDelivery couldBurn : Bool) : Bool := lettersByDelivery || couldBurn

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רבא", "לרב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 3 = ["לרב", "נחמן", "כמאן"]) else
  if p = «rabi» then decide ((words.drop 5).take 3 = ["כמאן", "כרבי", "דאמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 5 = ["כרבי", "דאמר", "אותיות", "נקנות", "במסירה"]) ∧
    (believed true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 5 = ["שאני", "הכא", "דאי", "בעיא", "קלתיה"]) ∧
    (believed l true = true ∧ (believed l c = false ↔ l = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.SheCouldHaveBurnedIt
