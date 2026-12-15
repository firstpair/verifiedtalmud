import VerifiedTalmud.Catalog
/-! 76a:13–15. The proposed reading redirects Shimon’s comment. The two exclusions concern enhanced payments, leaving ordinary restitution outside this test. Compare passing these two tests for private and sacred property. Passing alone does not establish liability. -/
namespace Talmud.ShimonAndTheTwoExcludedThefts
open Catalog

def paragraph13 : List String := ["אמרי", "ר\"ש", "אמילתא", "אחריתי", "קאי"]
def paragraph14 : List String := ["והכי", "קתני", "אין", "הגונב", "אחר", "הגנב", "משלם", "תשלומי", "ד'", "וה'", "וכן", "גונב", "הקדש", "מבית", "בעלים", "פטור"]
def paragraph15 : List String := ["מ\"ט", "(שמות", "כב,", "ו)", "וגונב", "מבית", "האיש", "ולא", "מבית", "הקדש"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev teacher := «shimon-bar-yochai»
abbrev passes (fromThief sacred : Bool) := !fromThief && !sacred

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["אמרי", "ר\"ש", "אמילתא", "אחריתי", "קאי"] ∧
     (words.drop 7).take 8 = ["אין", "הגונב", "אחר", "הגנב", "משלם", "תשלומי", "ד'", "וה'"] ∧
     (words.drop 15).take 6 = ["וכן", "גונב", "הקדש", "מבית", "בעלים", "פטור"]) ∧
    (teacher = «shimon-bar-yochai» ∧ passes true false = false ∧ passes false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 6 = ["וגונב", "מבית", "האיש", "ולא", "מבית", "הקדש"]) ∧
    (passes t true ≠ passes t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShimonAndTheTwoExcludedThefts
