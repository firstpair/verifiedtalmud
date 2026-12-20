import VerifiedTalmud.Catalog
/-! 23b:9, 23b:10–12, 23b:14–15. Model only the allocation of legal capacity in the two rules, holding their other prerequisites independent. Compare removal of the stated restriction from either rule. The first clause limits an attendant detail and explicitly includes both in the underlying rule. In the other two examples the contrast concerns the act itself. Compare the resulting three coordinates. For the incomplete or barred unions both outcomes are refused. Compare the later case of the husband declining in an otherwise eligible union. Here the two coordinates are drinking and immediate collection in these examples. -/
namespace Talmud.DifferentEffectsOfExclusion
open Catalog

def paragraph9 : List String := ["האיש", "מקדש", "את", "בתו", "ואין", "האשה", "מקדשת", "את", "בתה", "דכתיב", "(דברים", "כב,", "טז)", "את", "בתי", "נתתי", "לאיש", "הזה", "האיש", "מוכר", "את", "בתו", "ואין", "האשה", "מוכרת", "את", "בתה", "דכתיב", "(שמות", "כא,", "ז)", "כי", "ימכור", "איש", "את", "בתו"]
def paragraph10 : List String := ["האיש", "נסקל", "ערום", "כו'", "מ\"ט", "(ויקרא", "כד,", "יד)", "ורגמו", "אותו", "מאי", "אותו", "אילימא", "אותו", "ולא", "אותה", "והכתיב", "(דברים", "יז,", "ה)", "והוצאת", "את", "האיש", "ההוא", "או", "את", "האשה", "ההיא", "אלא", "אותו", "בלא", "כסותו", "ולא", "אותה", "בלא", "כסותה"]
def paragraph11 : List String := ["האיש", "נתלה", "ואין", "כו'", "מ\"ט", "אמר", "קרא", "(דברים", "כא,", "כב)", "ותלית", "אותו", "על", "עץ", "אותו", "ולא", "אותה"]
def paragraph12 : List String := ["האיש", "נמכר", "בגניבתו", "ואין", "האשה", "נמכרת", "בגניבתה", "מ\"ט", "אמר", "קרא", "(שמות", "כב,", "ב)", "ונמכר", "בגניבתו", "בגניבתו", "ולא", "בגניבתה"]
def paragraph14 : List String := ["מתני׳", "ארוסה", "ושומרת", "יבם", "לא", "שותות", "ולא", "נוטלות", "כתובה", "שנאמר", "(במדבר", "ה,", "כט)", "אשר", "תשטה", "אשה", "תחת", "אישה", "פרט", "לארוסה", "ושומרת", "יבם"]
def paragraph15 : List String := ["אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת"]
def context24ap1 : List String := ["ונתינה", "לישראל", "ובת", "ישראל", "לממזר", "ולנתין", "לא", "שותות", "ולא", "נוטלות", "כתובה"]
def context24ap3 : List String := ["אמר", "בעלה", "איני", "משקה", "ושבעלה", "בא", "עליה", "בדרך", "נוטלות", "כתובה", "ולא", "שותות"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph14 ++ paragraph15

def excludedFromBoth (incomplete barred : Bool) := incomplete || barred
def outcome (incomplete barred refusal : Bool) :=
  (!(excludedFromBoth incomplete barred || refusal), !excludedFromBoth incomplete barred && refusal)

theorem twoAuthorities (father a b : Bool) :
    ((words.drop 0).take 4 = ["האיש", "מקדש", "את", "בתו"] ∧
     (words.drop 18).take 4 = ["האיש", "מוכר", "את", "בתו"]) ∧
    (((father && a, father && b) ≠ (a,b)) ↔ father = false ∧ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases father <;> cases a <;> cases b <;> decide

theorem scopeOfPronoun (m : Bool) :
    ((words.drop 64).take 8 = ["אלא", "אותו", "בלא", "כסותו", "ולא", "אותה", "בלא", "כסותה"] ∧
     (words.drop 82).take 7 = ["ותלית", "אותו", "על", "עץ", "אותו", "ולא", "אותה"] ∧
     (words.drop 104).take 3 = ["בגניבתו", "ולא", "בגניבתה"]) ∧
    ((true,m,m) ≠ (m,m,m) ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem newMishna (r : Bool) :
    ((context24ap1.drop 2).take 9 = ["ובת", "ישראל", "לממזר", "ולנתין", "לא", "שותות", "ולא", "נוטלות", "כתובה"] ∧
     (context24ap3.drop 8).take 4 = ["נוטלות", "כתובה", "ולא", "שותות"] ∧
     (words.drop 125).take 4 = ["פרט", "לארוסה", "ושומרת", "יבם"] ∧
     (words.drop 129).take 8 = ["אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת"]) ∧
    (outcome true false false = outcome false true false ∧ (outcome false false r = (false,true) ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DifferentEffectsOfExclusion
