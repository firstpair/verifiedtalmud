import VerifiedTalmud.Catalog
/-! 28b:1. If he first ate the loaf that was the condition and then the forbidden loaf, the warning was certain and he is liable to lashes. The first flag is that he ate the forbidden loaf first; the second that a doubtful warning counts as a warning. Then the warning was doubtful, and the dispute between Rabbi Yoḥanan and Reish Lakish decides it: whoever holds a doubtful warning is a warning makes him liable, whoever holds it is not exempts him. -/
namespace Talmud.DoubtfulWarningForAConditionalOath
open Catalog

def words : List String := ["שתיהן", "במזיד", "אכליה", "לתנאיה", "והדר", "אכליה", "לאיסוריה", "מיחייב", "אכליה", "לאיסוריה", "והדר", "אכליה", "לתנאיה", "פלוגתא", "דרבי", "יוחנן", "וריש", "לקיש", "למ\"ד", "התראת", "ספק", "שמה", "התראה", "חייב", "למ\"ד", "לאו", "שמה", "התראה", "פטור"]

abbrev lashes (forbiddenFirst doubtfulWarningCounts : Bool) := !forbiddenFirst || doubtfulWarningCounts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 6 = ["אכליה", "לתנאיה", "והדר", "אכליה", "לאיסוריה", "מיחייב"]) ∧
    (lashes false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 6 = ["למ\"ד", "התראת", "ספק", "שמה", "התראה", "חייב"]) ∧
    (lashes true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoubtfulWarningForAConditionalOath
