import VerifiedTalmud.Catalog
/-! 50b:10–12. Let h be the number of units in a half-tenth. Each priest supplies a full tenth and offers one half. Represent the recited teaching before Rav Naḥman, without taking it as his ruling. Count both remaining portions in the overnight delay. -/
namespace Talmud.TheSuccessorsFreshTenthAndTwoRemainders
open Catalog

def paragraph10 : List String := ["כ\"ג", "שהקריב", "מחצה", "שחרית", "ומת", "ומינו", "אחר", "תחתיו", "יכול", "יביא", "חצי", "עשרון", "מביתו", "או", "חצי", "עשרונו", "של", "ראשון", "ת\"ל", "ומחציתה", "בערב", "מחצה", "משלם", "הוא", "מביא", "ומקריב"]
def paragraph11 : List String := ["הא", "כיצד", "מביא", "עשרון", "שלם", "וחוצהו", "ומקריב", "ומחצה", "אבד", "נמצאו", "שני", "חצאין", "אובדין", "ושני", "חצאין", "קריבין:"]
def paragraph12 : List String := ["תני", "תנא", "קמיה", "דר\"נ", "מחצה", "ראשון", "ומחצה", "שני", "תעובר", "צורתן", "ויצאו", "לבית", "השריפה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev unused (brought offered : Nat) := brought - offered
abbrev hearer := «rav-nachman-b-yaakov»

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 45).take 1 = ["דר\"נ"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 5 = ["מחצה", "משלם", "הוא", "מביא", "ומקריב"] ∧
     (words.drop 35).take 7 = ["נמצאו", "שני", "חצאין", "אובדין", "ושני", "חצאין", "קריבין:"]) ∧
    (unused (2*h) h + unused (2*h) h = h+h ∧ unused (2*h) h + unused (2*h) h + (h+h) = 4*h) := by
  refine ⟨by decide, ?_⟩
  unfold unused; omega

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 42).take 4 = ["תני", "תנא", "קמיה", "דר\"נ"] ∧
     (words.drop 46).take 9 = ["מחצה", "ראשון", "ומחצה", "שני", "תעובר", "צורתן", "ויצאו", "לבית", "השריפה"]) ∧
    (hearer = «rav-nachman-b-yaakov» ∧ [unused 2 1, unused 2 1].sum = unused 4 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSuccessorsFreshTenthAndTwoRemainders
