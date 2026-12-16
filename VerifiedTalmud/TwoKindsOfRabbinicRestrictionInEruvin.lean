import VerifiedTalmud.Catalog
/-! 68a:1–2. Both examples are rabbinic restrictions. The answer also tests whether there is an act of the relevant kind. The Master in the reply refers to Rabba in the aligned account. Holding the first example fixed, only a second case involving an act in the sense at issue matches it. The answer explicitly excludes an instruction to heat water. -/
namespace Talmud.TwoKindsOfRabbinicRestrictionInEruvin
open Catalog

def paragraph1 : List String := ["מה", "הזאה", "שבות", "ואינה", "דוחה", "את", "השבת", "אף", "אמירה", "לנכרי", "שבות", "ואינה", "דוחה", "את", "השבת"]
def paragraph2 : List String := ["א\"ל", "ולא", "שני", "לך", "בין", "שבות", "דאית", "ביה", "מעשה", "לשבות", "דלית", "ביה", "מעשה", "דהא", "מר", "לא", "אמר", "לנכרי", "זיל", "אחים"]

def words : List String := paragraph1 ++ paragraph2
abbrev sameBasis119 (rabbinicA rabbinicB actA actB : Bool) := rabbinicA && rabbinicB && (actA == actB)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 29).take 1 = ["מר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["מה", "הזאה", "שבות", "ואינה", "דוחה", "את", "השבת"] ∧
     (words.drop 7).take 8 = ["אף", "אמירה", "לנכרי", "שבות", "ואינה", "דוחה", "את", "השבת"]) ∧
    (sameBasis119 true true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 19).take 9 = ["בין", "שבות", "דאית", "ביה", "מעשה", "לשבות", "דלית", "ביה", "מעשה"] ∧
     (words.drop 28).take 7 = ["דהא", "מר", "לא", "אמר", "לנכרי", "זיל", "אחים"]) ∧
    (sameBasis119 true true true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoKindsOfRabbinicRestrictionInEruvin
