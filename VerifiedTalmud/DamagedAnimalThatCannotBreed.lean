import VerifiedTalmud.Catalog
/-! 2b:15–17. The first flag records that the animal can be cured, the second that it can still be bred. An incurable animal counts as one sold for slaughter. He answers that a damaged animal does not accept a male, so the second flag is false for it and his permission stands. -/
namespace Talmud.DamagedAnimalThatCannotBreed
open Catalog

def paragraph15 : List String := ["הכי", "קא\"ל", "טעמא", "דידן", "משום", "דאתיא", "לאיחלופי", "בבהמה", "אלא", "את", "מ\"ט", "שרית", "משום", "דאין", "יכולה", "להתרפאות", "כמאן", "דזבנה", "לשחיטה", "דמי"]
def paragraph16 : List String := ["והלא", "מרביעין", "עליה", "ויולדת", "וכיון", "דמרביעין", "עליה", "ויולדת", "משהא", "לה"]
def paragraph17 : List String := ["ואמר", "להו", "לכשתלד", "דלא", "מקבלת", "זכר"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev yehudaPermits (curable acceptsMale : Bool) := !curable && !acceptsMale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["מ\"ט", "שרית"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 4 = ["כמאן", "דזבנה", "לשחיטה", "דמי"]) ∧
    (yehudaPermits true m = false ∧ (yehudaPermits false m = true ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 4 = ["לכשתלד", "דלא", "מקבלת", "זכר"]) ∧
    (yehudaPermits false false = true ∧ yehudaPermits false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DamagedAnimalThatCannotBreed
