import VerifiedTalmud.Catalog
/-! 26b:5–7. “You shall not rob”, “you shall surely return them” and “you may not disregard”: all three. Only “you may not disregard”: one, whatever his intent at the taking; taking before despair to return it and later deciding to steal also violates one, “you shall surely return them”. -/
namespace Talmud.RavaOnTakingALostSela
open Catalog

def paragraph5 : List String := ["ואמר", "רבא", "ראה", "סלע", "שנפלה", "נטלה", "לפני", "יאוש", "על", "מנת", "לגוזלה", "עובר", "בכולן", "משום", "(ויקרא", "יט,", "יג)", "לא", "תגזול", "ומשום", "(דברים", "כב,", "א)", "השב", "תשיבם", "ומשום", "(דברים", "כב,", "ג)", "לא", "תוכל", "להתעלם", "ואע\"ג", "דחזרה", "לאחר", "יאוש", "מתנה", "הוא", "דיהיב", "ליה", "ואיסורא", "דעבד", "עבד"]
def paragraph6 : List String := ["נטלה", "לפני", "יאוש", "על", "מנת", "להחזירה", "ולאחר", "יאוש", "נתכוין", "לגוזלה", "עובר", "משום", "השב", "תשיבם"]
def paragraph7 : List String := ["המתין", "לה", "עד", "שנתיאשו", "הבעלים", "ונטלה", "אינו", "עובר", "אלא", "משום", "לא", "תוכל", "להתעלם", "בלבד"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev violations (tookBeforeDespair meantToSteal : Bool) : Nat := if tookBeforeDespair then (if meantToSteal then 3 else 1) else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ואמר", "רבא", "ראה"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 5).take 8 = ["נטלה", "לפני", "יאוש", "על", "מנת", "לגוזלה", "עובר", "בכולן"]) ∧
    (violations true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 63).take 8 = ["אינו", "עובר", "אלא", "משום", "לא", "תוכל", "להתעלם", "בלבד"]) ∧
    (violations false s = 1 ∧ violations true false = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavaOnTakingALostSela
