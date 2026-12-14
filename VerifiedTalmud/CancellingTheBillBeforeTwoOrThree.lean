import VerifiedTalmud.Catalog
/-! 32b:11. The flag says the ruling follows Rav Naḥman; the number is how many sat with him. Rav Sheshet reads “court” as three. Rav Naḥman says two are also called a court, so two suffice. -/
namespace Talmud.CancellingTheBillBeforeTwoOrThree
open Catalog

def words : List String := ["רב", "ששת", "אמר", "בפני", "ג'", "ב\"ד", "קתני", "ורב", "נחמן", "אמר", "בפני", "ב'", "לבי", "תרי", "נמי", "ב\"ד", "קרי", "להו", "אמר", "רב", "נחמן", "מנא", "אמינא", "לה", "דתנן", "מוסרני", "לפניכם"]

abbrev validCancel (nahmanView : Bool) (present : Nat) : Bool := if nahmanView then present ≥ 2 else present ≥ 3

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 1 = ["ששת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["רב", "ששת", "אמר", "בפני"]) ∧
    (validCancel false 3 = true ∧ validCancel false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 3 = ["לבי", "תרי", "נמי"]) ∧
    (validCancel true 2 = true ∧ validCancel true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CancellingTheBillBeforeTwoOrThree
