import VerifiedTalmud.Catalog
/-! 88b:13–14. The flags mark a detachable lamp and the priest wishing to move it. The priest did not move the lamp from its place, so with no wish to move it nothing moves. Read “the lamp would not move from its place”: the lamps were not detachable, so whatever the priest wished, the lamp did not move. -/
namespace Talmud.TheLampDidNotMove
open Catalog

def paragraph13 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "חכמים", "אומרים", "לא", "היו", "מזיזין", "אותה", "ממקומה"]
def paragraph14 : List String := ["מכלל", "דאיבעיא", "ליה", "לאוזוזה", "מצי", "מזיז", "לה", "אלא", "אימא", "לא", "היתה", "זזה", "ממקומה"]

def words : List String := paragraph13 ++ paragraph14
abbrev moved (detachable wished : Bool) : Bool := detachable && wished

theorem textualCase (d : Bool) :
    ((words.drop 8).take 5 = ["לא", "היו", "מזיזין", "אותה", "ממקומה"]) ∧
    (moved d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w : Bool) :
    ((words.drop 20).take 6 = ["אלא", "אימא", "לא", "היתה", "זזה", "ממקומה"]) ∧
    (moved false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheLampDidNotMove
