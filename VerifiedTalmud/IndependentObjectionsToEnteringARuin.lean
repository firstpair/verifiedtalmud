import VerifiedTalmud.Catalog
/-! 3b:1–5. The three coordinates record suspicion, collapse and demons in the discussion. A recent ruin removes the second concern, and a pair the third. The pair’s reputation leaves the first. The pair removes both rival objections. The remaining distinction is whether the ruin is recent. -/
namespace Talmud.IndependentObjectionsToEnteringARuin
open Catalog

def paragraph1 : List String := ["בחדתי"]
def paragraph2 : List String := ["ותיפוק", "ליה", "משום", "מזיקין", "בתרי"]
def paragraph3 : List String := ["אי", "בתרי", "חשד", "נמי", "ליכא", "בתרי", "ופריצי."]
def paragraph4 : List String := ["מפני", "המפולת", "ותיפוק", "ליה", "משום", "חשד", "ומזיקין"]
def paragraph5 : List String := ["בתרי", "וכשרי."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev hazards140 (recent pair upright : Bool) := ((!pair || !upright), !recent, !pair)

theorem textualCase  :
    ((words.drop 0).take 1 = ["בחדתי"] ∧
     (words.drop 3).take 3 = ["משום", "מזיקין", "בתרי"] ∧
     (words.drop 11).take 2 = ["בתרי", "ופריצי."]) ∧
    (hazards140 true true false = (true,false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 13).take 2 = ["מפני", "המפולת"] ∧
     (words.drop 20).take 2 = ["בתרי", "וכשרי."]) ∧
    (hazards140 r true true = (false,!r,false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.IndependentObjectionsToEnteringARuin
