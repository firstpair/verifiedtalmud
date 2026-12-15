import VerifiedTalmud.Catalog
/-! 46a:7–8. Compare the suggested readings of the historical acquisition rule. Distinguish full acquisition from a right to labor. Rav Aha’s proposed restriction agrees with the broader reading when payment and immersion have both occurred. -/
namespace Talmud.TheCombinedConditionInAhasObjection
open Catalog

def paragraph7 : List String := ["ולא", "הם", "קונים", "מכם", "למאי", "אילימא", "למעשה", "ידיו", "אטו", "עובד", "כוכבים", "לא", "קני", "ליה", "לישראל", "למעשה", "ידיו", "והכתיב", "(ויקרא", "כה,", "מז)", "או", "לעקר", "משפחת", "גר", "ואמר", "מר", "משפחת", "גר", "זה", "העובד", "כוכבים", "אלא", "לאו", "לגופיה", "וקאמר", "רחמנא", "אתם", "קונין", "מהם", "אפילו", "גופיה"]
def paragraph8 : List String := ["פריך", "רב", "אחא", "אימא", "בכספא", "ובטבילה", "קשיא"]

def words : List String := paragraph7 ++ paragraph8
abbrev acquired (combined paid immersed : Bool) := paid && (!combined || immersed)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 43).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (p i : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 32).take 3 = ["אלא", "לאו", "לגופיה"] ∧
     (words.drop 37).take 5 = ["אתם", "קונין", "מהם", "אפילו", "גופיה"]) ∧
    (acquired false p i ≠ acquired true p i ↔ p = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     (words.drop 42).take 7 = ["פריך", "רב", "אחא", "אימא", "בכספא", "ובטבילה", "קשיא"]) ∧
    (acquired true true true = true ∧ acquired false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCombinedConditionInAhasObjection
