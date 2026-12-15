import VerifiedTalmud.Catalog
/-! 66a:18. Distinguish identity from value in the two proposals. Assume an exact cash payment with no return in kind. The excerpt ends at Rav Yehuda’s attribution. Test exact valuation without assigning a ruling to him. -/
namespace Talmud.ReturnOfAppraisedMaritalProperty
open Catalog

def words : List String := ["איתמר", "המכנסת", "שום", "לבעלה", "היא", "אומרת", "כלי", "אני", "נוטלת", "והוא", "אומר", "דמים", "אני", "נותן", "הדין", "עם", "מי", "רב", "יהודה", "אמר"]

abbrev objectClaim (sameItem : Bool) := sameItem
abbrev valueClaim (appraisal payment : Nat) := appraisal = payment

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 1).take 3 = ["המכנסת", "שום", "לבעלה"] ∧
     (words.drop 6).take 3 = ["כלי", "אני", "נוטלת"] ∧
     (words.drop 11).take 3 = ["דמים", "אני", "נותן"]) ∧
    (valueClaim n n ∧ objectClaim false = false) := by
  refine ⟨by decide, ?_⟩
  simp [valueClaim, objectClaim]

theorem consequence (a p : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 6 = ["הדין", "עם", "מי", "רב", "יהודה", "אמר"]) ∧
    (valueClaim a p ↔ p ≤ a ∧ a ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold valueClaim; omega

end Talmud.ReturnOfAppraisedMaritalProperty
