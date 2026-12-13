import VerifiedTalmud.Catalog
/-! 3b:23–25. Use the same terminal evening for both proposals and let the alternative starting points be consecutive evening and dawn. The difference in duration equals exactly the intervening night, without assuming equal day and night. Under the same endpoint convention, the evening-to-evening reading gives twice the dawn-to-evening duration only if daylight and darkness have equal lengths. -/
namespace Talmud.DavidAndTheTwoReadingsOfTwilight
open Catalog

def paragraph23 : List String := ["ונשף", "אורתא", "הוא", "הא", "נשף", "צפרא", "הוא", "דכתיב", "(שמואל", "א", "ל)ויכם", "דוד", "מהנשף", "ועד", "הערב", "למחרתם", "מאי", "לאו", "מצפרא", "ועד", "ליליא"]
def paragraph24 : List String := ["לא", "מאורתא", "ועד", "אורתא"]
def paragraph25 : List String := ["אי", "הכי", "לכתוב", "מהנשף", "ועד", "הנשף", "או", "מהערב", "ועד", "הערב"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
def spanDays (night daylight : Nat) (fromEvening : Bool) := if fromEvening then night+daylight else daylight

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 11).take 1 = ["דוד"]) else
  false

theorem textualCase (n d : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 11).take 5 = ["דוד", "מהנשף", "ועד", "הערב", "למחרתם"] ∧
     (words.drop 18).take 3 = ["מצפרא", "ועד", "ליליא"] ∧
     (words.drop 22).take 3 = ["מאורתא", "ועד", "אורתא"]) ∧
    (spanDays n d true - spanDays n d false = n) := by
  refine ⟨by decide, ?_⟩
  simp [spanDays]

theorem consequence (n d : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 0).take 7 = ["ונשף", "אורתא", "הוא", "הא", "נשף", "צפרא", "הוא"] ∧
     (words.drop 28).take 7 = ["מהנשף", "ועד", "הנשף", "או", "מהערב", "ועד", "הערב"]) ∧
    (spanDays n d true = 2 * spanDays n d false ↔ n = d) := by
  refine ⟨by decide, ?_⟩
  simp [spanDays]; omega

end Talmud.DavidAndTheTwoReadingsOfTwilight
