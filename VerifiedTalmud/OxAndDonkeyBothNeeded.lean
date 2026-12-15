import VerifiedTalmud.Catalog
/-! 54a:5–6. An ox alone would suggest only what is offered on the altar, a donkey alone only what is sanctified as a firstborn; neither teaches the other, so two details. Anything that dies, birds included: the flags mark an animal and a bird. -/
namespace Talmud.OxAndDonkeyBothNeeded
open Catalog

def paragraph5 : List String := ["א\"כ", "נכתוב", "רחמנא", "חד", "פרטא", "הי", "נכתוב", "אי", "כתב", "שור", "הוה", "אמינא", "קרב", "לגבי", "מזבח", "אין", "שאינו", "קרב", "לגבי", "מזבח", "לא", "ואי", "כתב", "רחמנא", "חמור", "ה\"א", "קדוש", "בבכורה", "אין", "שאין", "קדוש", "בבכורה", "לא"]
def paragraph6 : List String := ["אלא", "אמר", "קרא", "(שמות", "כא,", "לד)", "והמת", "יהיה", "לו", "כל", "דבר", "מיתה"]

def words : List String := paragraph5 ++ paragraph6
abbrev detailsNeeded (oxTeachesDonkey donkeyTeachesOx : Bool) : Nat := (if oxTeachesDonkey then 0 else 1) + (if donkeyTeachesOx then 0 else 1)
abbrev pitLiable (animal bird : Bool) : Bool := animal || bird

theorem textualCase  :
    ((words.drop 7).take 8 = ["אי", "כתב", "שור", "הוה", "אמינא", "קרב", "לגבי", "מזבח"]) ∧
    (detailsNeeded false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 39).take 6 = ["והמת", "יהיה", "לו", "כל", "דבר", "מיתה"]) ∧
    (pitLiable a b = true ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OxAndDonkeyBothNeeded
