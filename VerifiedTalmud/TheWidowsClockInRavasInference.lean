import VerifiedTalmud.Catalog
/-! 42a:4. Use whole months from death as in the aligned explanation and assume the other conditions for levirate marriage. Rava requires permission in the stronger case to suffice for the lesser. Any later starting date would violate that implication at the first eligible month. -/
namespace Talmud.TheWidowsClockInRavasInference
open Catalog

def words : List String := ["אמר", "רבא", "ק\"ו", "איסור", "כרת", "התרת", "איסור", "לאו", "לא", "כ\"ש:"]

abbrev elapsed1277 (start now : Nat) := start + 3 ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (death now : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 3 = ["איסור", "כרת", "התרת"]) ∧
    (elapsed1277 death now ↔ death ≤ now ∧ 3 ≤ now - death) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed1277
  omega

theorem consequence (death release : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["איסור", "לאו", "לא", "כ\"ש:"]) ∧
    (death < release → elapsed1277 death (death + 3) ∧ ¬ elapsed1277 release (death + 3)) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed1277
  omega

end Talmud.TheWidowsClockInRavasInference
