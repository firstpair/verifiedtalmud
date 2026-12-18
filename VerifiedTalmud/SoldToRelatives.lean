import VerifiedTalmud.Catalog
/-! 20a:1–2. Even to relatives; the flag says whether the buyer is a relative. From the verse, since logic would fail. -/
namespace Talmud.SoldToRelatives
open Catalog

def paragraph1 : List String := ["לקרובים"]
def paragraph2 : List String := ["והלא", "דין", "הוא", "אם", "מוכרה", "לפסולין", "לא", "ימכרנה", "לקרובים", "מה", "למוכרה", "לפסולין", "שאם", "רצה", "לייעד", "מייעד", "ימכרנה", "לקרובים", "שאם", "רצה", "לייעד", "אינו", "מייעד", "אמר", "קרא", "לאמה", "מלמד", "שמוכרה", "לקרובים"]

def words : List String := paragraph1 ++ paragraph2
abbrev sells2634 (relative : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לקרובים"]) ∧
    (sells2634 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["אמר", "קרא", "לאמה", "מלמד", "שמוכרה", "לקרובים"]) ∧
    (sells2634 true = true ∧ sells2634 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoldToRelatives
