import VerifiedTalmud.Catalog
/-! 24a:16–17. The flags record an opening into the yard and that it was made before the yard was enclosed. Both conditions are needed. The case of a threshing floor in the next paragraph is not modeled. -/
namespace Talmud.YardOpenedBeforeEnclosed
open Catalog

def paragraph16 : List String := ["אמר", "רב", "כהנא", "רחבה", "שאחורי", "הבתים", "אין", "מטלטלין", "בו", "אלא", "בד'", "אמות"]
def paragraph17 : List String := ["ואמר", "רב", "נחמן", "אם", "פתח", "לו", "פתח", "מותר", "לטלטל", "בכולו", "פתח", "מתירו", "ולא", "אמרן", "אלא", "שפתח", "ולבסוף", "הוקף", "אבל", "הוקף", "ולבסוף", "פתח", "לא"]

def words : List String := paragraph16 ++ paragraph17
abbrev wholeYard (opening openedFirst : Bool) := opening && openedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 3 = ["ואמר", "רב", "נחמן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 7 = ["רחבה", "שאחורי", "הבתים", "אין", "מטלטלין", "בו", "אלא"]) ∧
    (wholeYard false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (o f : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 8 = ["שפתח", "ולבסוף", "הוקף", "אבל", "הוקף", "ולבסוף", "פתח", "לא"]) ∧
    (wholeYard o f = true ↔ o = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.YardOpenedBeforeEnclosed
