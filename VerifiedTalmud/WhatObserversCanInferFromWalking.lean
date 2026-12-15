import VerifiedTalmud.Catalog
/-! 39a:1–3. Use the presence of a plausible alternate explanation as the test of visibility here. The bathhouse example is treated as unambiguous. Study and a lost donkey supply distinct explanations for the walk to establish an eiruv. Neither identifies its actual purpose to observers. -/
namespace Talmud.WhatObserversCanInferFromWalking
open Catalog

def paragraph1 : List String := ["לא", "יטייל", "אדם", "על", "פתח", "מדינה", "כדי", "שיכנס", "למרחץ", "מיד", "הדר", "ביה"]
def paragraph2 : List String := ["ולא", "היא", "שמע", "ליה", "ולא", "הדר", "ביה", "התם", "מוכחא", "מילתא", "הכא", "לאו", "מוכחא", "מילתא", "היא"]
def paragraph3 : List String := ["אי", "צורבא", "מרבנן", "הוא", "אמרי'", "שמעתא", "משכתיה", "ואי", "עם", "הארץ", "הוא", "אמרי'", "חמרא", "אירכס", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev alternate (scholar : Bool) := if scholar then "study" else "donkey"
abbrev obvious (alternatives : List String) := alternatives.isEmpty

theorem textualCase  :
    ((words.drop 0).take 6 = ["לא", "יטייל", "אדם", "על", "פתח", "מדינה"] ∧
     (words.drop 19).take 8 = ["התם", "מוכחא", "מילתא", "הכא", "לאו", "מוכחא", "מילתא", "היא"]) ∧
    (obvious [] = true ∧ obvious [alternate true] = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 27).take 7 = ["אי", "צורבא", "מרבנן", "הוא", "אמרי'", "שמעתא", "משכתיה"] ∧
     (words.drop 34).take 8 = ["ואי", "עם", "הארץ", "הוא", "אמרי'", "חמרא", "אירכס", "ליה"]) ∧
    (alternate s ≠ alternate (!s) ∧ obvious [alternate s] = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhatObserversCanInferFromWalking
