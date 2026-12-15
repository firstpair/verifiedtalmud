import VerifiedTalmud.Catalog
/-! 34b:16. Take the comparison as a conditional argument. Assume the relevant consequence would extend from the carcass to the burnt offering and use its absence in the latter as the aligned objection. Separate the two predicates. The aligned explanation supplies the burnt offering as a case with restricted benefit but no liability for misuse. -/
namespace Talmud.TheMoreStringentStomachComparison
open Catalog

def words : List String := ["אמר", "רבא", "תרוייהו", "תננהי", "מדקא\"ל", "מפני", "שמעמידין", "בקיבת", "נבילה", "וקא", "מהדר", "ליה", "והלא", "קיבת", "עולה", "חמורה", "מקיבת", "נבילה"]

abbrev monotone (less greater : Bool) := less = true → greater = true
abbrev burntOffering := (true, false)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 6 = ["והלא", "קיבת", "עולה", "חמורה", "מקיבת", "נבילה"]) ∧
    (monotone l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["מפני", "שמעמידין", "בקיבת", "נבילה"] ∧
     (words.drop 9).take 9 = ["וקא", "מהדר", "ליה", "והלא", "קיבת", "עולה", "חמורה", "מקיבת", "נבילה"]) ∧
    (burntOffering.1 = true ∧ (monotone l burntOffering.2 ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheMoreStringentStomachComparison
