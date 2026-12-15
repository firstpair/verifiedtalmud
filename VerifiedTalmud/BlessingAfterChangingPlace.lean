import VerifiedTalmud.Catalog
/-! 101b:4–5. The first flag says he changed his place, the second that the food requires its blessing afterward in its place. Rav Ḥisda requires a new blessing only for foods that do not; for the others he returns to his first meal. Same flags: Rav Sheshet requires a new blessing after a change of place for both kinds of food, so the second flag makes no difference. -/
namespace Talmud.BlessingAfterChangingPlace
open Catalog

def paragraph4 : List String := ["ותו", "יתיב", "רב", "חסדא", "וקאמר", "משמיה", "דנפשיה", "הא", "דאמרת", "שינוי", "מקום", "צריך", "לברך", "לא", "אמרן", "אלא", "בדברים", "שאין", "טעונין", "ברכה", "לאחריהן", "במקומן"]
def paragraph5 : List String := ["אבל", "דברים", "הטעונין", "ברכה", "לאחריהן", "במקומן", "אין", "צריך", "לברך", "מאי", "טעמא", "לקיבעא", "קמא", "הדר", "ורב", "ששת", "אמר", "אחד", "זה", "ואחד", "זה", "צריך", "לברך"]

def words : List String := paragraph4 ++ paragraph5
abbrev blessHisda (changedPlace needsBlessingInPlace : Bool) : Bool := changedPlace && !needsBlessingInPlace
abbrev blessSheshet (changedPlace needsBlessingInPlace : Bool) : Bool := changedPlace || (changedPlace && needsBlessingInPlace)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 3 = ["יתיב", "רב", "חסדא"]) else
  if p = «rav-sheshet» then decide ((words.drop 36).take 3 = ["ורב", "ששת", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 13).take 9 = ["לא", "אמרן", "אלא", "בדברים", "שאין", "טעונין", "ברכה", "לאחריהן", "במקומן"]) ∧
    (blessHisda true false = true ∧ blessHisda c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 39).take 6 = ["אחד", "זה", "ואחד", "זה", "צריך", "לברך"]) ∧
    (blessSheshet true n = true ∧ blessSheshet false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.BlessingAfterChangingPlace
