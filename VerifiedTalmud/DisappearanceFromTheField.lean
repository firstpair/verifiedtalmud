import VerifiedTalmud.Catalog
/-! 51b:10–13. Model the leaves as running out for wild animals and the roots as remaining available. For these examples removal entails seventh-year status. Persistent roots show the converse fails. Use left for scales or horns and right for fins or hooves respectively. Identify the counterexample to reversal of either textual implication without making a biological classification. -/
namespace Talmud.DisappearanceFromTheField
open Catalog

def paragraph10 : List String := ["כל", "שיש", "לו", "ביעור", "יש", "לו", "שביעית", "ויש", "שיש", "לו", "שביעית", "ואין", "לו", "ביעור"]
def paragraph11 : List String := ["גמ׳", "כגון", "עלה", "הלוף", "שוטה", "והדנדנה", "יש", "שיש", "לו", "שביעית", "ואין", "לו", "ביעור", "עיקר", "הלוף", "שוטה", "ועיקר", "הדנדנה"]
def paragraph12 : List String := ["דכתיב", "(ויקרא", "כה,", "ז)", "ולבהמתך", "ולחיה", "אשר", "בארצך", "תהיה", "כל", "תבואתה", "לאכול", "כל", "זמן", "שחיה", "אוכלת", "מן", "השדה", "אתה", "מאכיל", "לבהמתך", "בבית", "כלה", "לחיה", "מן", "השדה", "כלה", "לבהמתך", "שבבית", "והני", "לא", "כלו", "להו"]
def paragraph13 : List String := ["מתני׳", "כל", "שיש", "לו", "קשקשת", "יש", "לו", "סנפיר", "ויש", "שיש", "לו", "סנפיר", "ואין", "לו", "קשקשת", "כל", "שיש", "לו", "קרנים", "יש", "לו", "טלפים", "ויש", "שיש", "לו", "טלפים", "ואין", "לו", "קרנים"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def mustRemove (seventh available : Bool) := seventh && !available
def oneWay (left right : Bool) := !left || right

theorem textualCase (s a : Bool) :
    ((words.drop 0).take 7 = ["כל", "שיש", "לו", "ביעור", "יש", "לו", "שביעית"] ∧
     (words.drop 16).take 4 = ["עלה", "הלוף", "שוטה", "והדנדנה"] ∧
     (words.drop 27).take 5 = ["עיקר", "הלוף", "שוטה", "ועיקר", "הדנדנה"] ∧
     (words.drop 54).take 7 = ["כלה", "לחיה", "מן", "השדה", "כלה", "לבהמתך", "שבבית"] ∧
     (words.drop 61).take 4 = ["והני", "לא", "כלו", "להו"]) ∧
    (oneWay (mustRemove s a) s = true ∧ mustRemove true false = true ∧ mustRemove true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence (l r : Bool) :
    ((words.drop 66).take 7 = ["כל", "שיש", "לו", "קשקשת", "יש", "לו", "סנפיר"] ∧
     (words.drop 73).take 7 = ["ויש", "שיש", "לו", "סנפיר", "ואין", "לו", "קשקשת"] ∧
     (words.drop 80).take 14 = ["כל", "שיש", "לו", "קרנים", "יש", "לו", "טלפים", "ויש", "שיש", "לו", "טלפים", "ואין", "לו", "קרנים"]) ∧
    ((oneWay l r = true ∧ oneWay r l = false) ↔ l = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases r <;> decide

end Talmud.DisappearanceFromTheField
