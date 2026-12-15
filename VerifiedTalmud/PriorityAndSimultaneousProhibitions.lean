import VerifiedTalmud.Catalog
/-! 103a:6–10. The two successive explanations test opposite directions of adding a prohibition. Treat the two directions independently. Compare simultaneous inception with an already operative limb prohibition when tereifa cannot supervene. -/
namespace Talmud.PriorityAndSimultaneousProhibitions
open Catalog

def paragraph6 : List String := ["ואיבעית", "אימא", "דכ\"ע", "בהמה", "בחייה", "לאו", "לאברים", "עומדת", "ובמיתי", "איסור", "אבר", "מיחל", "אאיסור", "טרפה", "קא", "מיפלגי", "מר", "סבר", "אתי", "איסור", "אבר", "חייל", "אאיסור", "טרפה", "ומר", "סבר", "לא", "אתי", "איסור", "אבר", "חייל", "אאיסור", "טרפה"]
def paragraph7 : List String := ["איבעית", "אימא", "דכ\"ע", "בהמה", "בחייה", "לאברים", "עומדת", "וכגון", "שנטרפה", "לאחר", "מכאן", "ובמיתי", "איסור", "טרפה", "חייל", "אאיסור", "אבר", "קא", "מיפלגי"]
def paragraph8 : List String := ["מר", "סבר", "אתי", "וחייל", "ומר", "סבר", "לא", "אתי", "וחייל"]
def paragraph9 : List String := ["רבא", "אמר", "כגון", "שתלש", "ממנה", "אבר", "וטרפה", "בו", "מר", "סבר", "בהמה", "בחייה", "לאברים", "אינה", "עומדת", "איסור", "אבר", "ואיסור", "טרפה", "בהדי", "הדדי", "קאתו"]
def paragraph10 : List String := ["ומר", "סבר", "בהמה", "בחייה", "לאברים", "עומדת", "ולא", "אתי", "איסור", "טרפה", "חייל", "אאיסור", "אבר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
inductive Order where | limbFirst | tereifaFirst | simultaneous deriving DecidableEq
abbrev bothApply (o : Order) (limbOverTereifa tereifaOverLimb : Bool) := match o with
  | .limbFirst => tereifaOverLimb
  | .tereifaFirst => limbOverTereifa
  | .simultaneous => true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 61).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (l t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["ובמיתי", "איסור", "אבר", "מיחל", "אאיסור", "טרפה"] ∧
     (words.drop 44).take 6 = ["ובמיתי", "איסור", "טרפה", "חייל", "אאיסור", "אבר"] ∧
     (words.drop 52).take 9 = ["מר", "סבר", "אתי", "וחייל", "ומר", "סבר", "לא", "אתי", "וחייל"]) ∧
    (bothApply .limbFirst l t ≠ bothApply .tereifaFirst l t ↔ l ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 61).take 2 = ["רבא", "אמר"] ∧
     (words.drop 76).take 7 = ["איסור", "אבר", "ואיסור", "טרפה", "בהדי", "הדדי", "קאתו"] ∧
     (words.drop 89).take 7 = ["ולא", "אתי", "איסור", "טרפה", "חייל", "אאיסור", "אבר"]) ∧
    (bothApply .simultaneous l false = true ∧ bothApply .limbFirst l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.PriorityAndSimultaneousProhibitions
