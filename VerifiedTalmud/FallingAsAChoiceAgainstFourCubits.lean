import VerifiedTalmud.Catalog
/-! 10a:16–19. Assume the ordinance applies in this location and there is no contrary act. The objection treats speech as unnecessary. Falling signals rejection of acquisition by proximity and does not itself acquire. Compare the two silent cases inside the area. -/
namespace Talmud.FallingAsAChoiceAgainstFourCubits
open Catalog

def paragraph16 : List String := ["ואי", "אמרת", "ארבע", "אמות", "של", "אדם", "קונות", "לו", "בכל", "מקום", "נקנו", "ליה", "ארבע", "אמות", "דידיה"]
def paragraph17 : List String := ["הכא", "במאי", "עסקינן", "דלא", "אמר", "אקני"]
def paragraph18 : List String := ["ואי", "תקון", "רבנן", "כי", "לא", "אמר", "מאי", "הוי"]
def paragraph19 : List String := ["כיון", "דנפל", "גלי", "דעתיה", "דבנפילה", "ניחא", "ליה", "דנקני", "בארבע", "אמות", "לא", "ניחא", "ליה", "דנקני"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev acquired135 (inside falls _speaks : Bool) := inside && !falls

theorem textualCase (s : Bool) :
    ((words.drop 2).take 8 = ["ארבע", "אמות", "של", "אדם", "קונות", "לו", "בכל", "מקום"] ∧
     (words.drop 18).take 3 = ["דלא", "אמר", "אקני"] ∧
     (words.drop 21).take 8 = ["ואי", "תקון", "רבנן", "כי", "לא", "אמר", "מאי", "הוי"]) ∧
    (acquired135 true false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    ((words.drop 29).take 4 = ["כיון", "דנפל", "גלי", "דעתיה"] ∧
     (words.drop 37).take 6 = ["בארבע", "אמות", "לא", "ניחא", "ליה", "דנקני"]) ∧
    (acquired135 true f false = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FallingAsAChoiceAgainstFourCubits
