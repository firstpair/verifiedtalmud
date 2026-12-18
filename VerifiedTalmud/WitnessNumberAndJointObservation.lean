import VerifiedTalmud.Catalog
/-! 30a:26–29. Under the proposed scriptural derivation, an express one overrides the default pair. The other tanna is Yehoshua ben Korha as specified in 30a:24 and the aligned translation. Hold all other conditions fixed for two witnesses. Only the first opinion requires joint observation. -/
namespace Talmud.WitnessNumberAndJointObservation
open Catalog

def paragraph26 : List String := ["ואיבעית", "אימא", "קרא", "דכתיב", "(ויקרא", "ה,", "א)", "והוא", "עד", "או", "ראה", "או", "ידע"]
def paragraph27 : List String := ["ותניא", "ממשמע", "שנאמר", "(דברים", "יט,", "טו)", "לא", "יקום", "עד", "איני", "יודע", "שהוא", "אחד", "מה", "תלמוד", "לומר", "אחד"]
def paragraph28 : List String := ["זה", "בנה", "אב", "כל", "מקום", "שנאמר", "עד", "הרי", "כאן", "שנים", "עד", "שיפרט", "לך", "הכתוב", "אחד"]
def paragraph29 : List String := ["ואפקיה", "רחמנא", "בלשון", "חד", "למימר", "עד", "דחזו", "תרווייהו", "כחד", "ואידך", "והוא", "עד", "או", "ראה", "או", "ידע", "מ\"מ:"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28 ++ paragraph29
abbrev number1459 (one : Bool) : Nat := if one then 1 else 2
abbrev combine1459 (korha joint : Bool) := number1459 false == 2 && (korha || joint)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 54).take 1 = ["ואידך"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 7).take 6 = ["והוא", "עד", "או", "ראה", "או", "ידע"] ∧
     (words.drop 26).take 4 = ["מה", "תלמוד", "לומר", "אחד"] ∧
     (words.drop 33).take 12 = ["כל", "מקום", "שנאמר", "עד", "הרי", "כאן", "שנים", "עד", "שיפרט", "לך", "הכתוב", "אחד"]) ∧
    (number1459 o = 2 ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 50).take 12 = ["עד", "דחזו", "תרווייהו", "כחד", "ואידך", "והוא", "עד", "או", "ראה", "או", "ידע", "מ\"מ:"]) ∧
    (combine1459 true j ≠ combine1459 false j ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.WitnessNumberAndJointObservation
