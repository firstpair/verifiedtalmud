import VerifiedTalmud.Catalog
/-! 120a:12–13. Count horn, ramp, base and square shape. Add two for the basin and stand and two for the breast and thigh to the four features. -/
namespace Talmud.GreatAndSmallAltar
open Catalog

def paragraph12 : List String := ["מר", "סבר", "מאהל", "מועד", "ואילך", "לא", "שנא", "במה", "גדולה", "ולא", "שנא", "במה", "קטנה", "ומר", "סבר", "בבמה", "גדולה", "אין", "בבמה", "קטנה", "לא"]
def paragraph13 : List String := ["תניא", "כותיה", "דרבי", "יוחנן", "דברים", "שבין", "במה", "גדולה", "לבמה", "קטנה", "קרן", "וכבש", "ויסוד", "וריבוע", "בבמה", "גדולה", "ואין", "קרן", "ויסוד", "וכבש", "וריבוע", "בבמה", "קטנה", "כיור", "וכנו", "בבמה", "גדולה", "ואין", "כיור", "וכנו", "בבמה", "קטנה", "חזה", "ושוק", "בבמה", "גדולה", "ואין", "חזה", "ושוק", "בבמה", "קטנה"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h r b q : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 6 = ["קרן", "וכבש", "ויסוד", "וריבוע", "בבמה", "גדולה"]) ∧
    (h = 1 → r = 1 → b = 1 → q = 1 → h + r + b + q = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 4 = ["כיור", "וכנו", "בבמה", "גדולה"] ∧
     (words.drop 53).take 4 = ["חזה", "ושוק", "בבמה", "גדולה"]) ∧
    (f = 4 → f + 2 + 2 = 8) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GreatAndSmallAltar
