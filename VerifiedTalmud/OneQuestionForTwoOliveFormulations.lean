import VerifiedTalmud.Catalog
/-! 30b:13–17. The repeated quantity is less unified than the single quantity. Model the two arguments as contrapositives. Conditionally assume a rebuke exactly when both formulations are unified. A separate reading for the single quantity already settles both. -/
namespace Talmud.OneQuestionForTwoOliveFormulations
open Catalog

def paragraph13 : List String := ["והי", "אתנייה", "אילימא", "כזית", "וכזית", "אתנייה", "האי", "לאו", "שיורא", "הוא", "אלא", "כזית", "כזית", "אתנייה"]
def paragraph14 : List String := ["ותיבעי", "ליה", "כזית", "וכזית"]
def paragraph15 : List String := ["סבר", "איבעי", "מיניה", "חדא", "דשמענא", "תרתי", "דאי", "בעינא", "כזית", "וכזית", "הא", "ניחא", "אי", "אמר", "לי", "כללא", "כ\"ש", "כזית", "למחר", "בחוץ", "אלא", "אי", "אמר", "לי", "פרטא", "אכתי", "כזית", "למחר", "בחוץ", "קא", "מיבעיא", "לי"]
def paragraph16 : List String := ["אי", "הכי", "השתא", "נמי", "התינח", "אי", "אמר", "ליה", "כזית", "למחר", "בחוץ", "פרטא", "כ\"ש", "כזית", "וכזית", "אלא", "אי", "א\"ל", "כללא", "אכתי", "כזית", "וכזית", "מיבעי", "ליה"]
def paragraph17 : List String := ["אם", "כן", "מרתח", "רתח"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev coherent (twoUnified oneUnified : Bool) := !twoUnified || oneUnified
abbrev inferredTwo (oneUnified rebuke : Bool) := oneUnified && rebuke

theorem textualCase (t o : Bool) :
    ((words.drop 30).take 8 = ["אי", "אמר", "לי", "כללא", "כ\"ש", "כזית", "למחר", "בחוץ"] ∧
     (words.drop 58).take 7 = ["כזית", "למחר", "בחוץ", "פרטא", "כ\"ש", "כזית", "וכזית"]) ∧
    (coherent t o = false ↔ t = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

theorem consequence (t o : Bool) :
    ((words.drop 65).take 9 = ["אלא", "אי", "א\"ל", "כללא", "אכתי", "כזית", "וכזית", "מיבעי", "ליה"] ∧
     (words.drop 74).take 4 = ["אם", "כן", "מרתח", "רתח"]) ∧
    (coherent t o = true → inferredTwo o (t && o) = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases o <;> decide

end Talmud.OneQuestionForTwoOliveFormulations
