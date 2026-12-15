import VerifiedTalmud.Catalog
/-! 46b:10. The earlier explanation of Rabbi Shimon’s prohibition on an oil lamp was rejected and a new one offered; the flags mark the rejection and the new explanation. Rava; anyone the model marks as explaining is he. -/
namespace Talmud.RavaOffersAnotherReason
open Catalog

def words : List String := ["אלא", "אמר", "רבא"]

abbrev standing (earlierRejected newOffered : Bool) : Bool := !earlierRejected || newOffered
abbrev explains (p : Person) : Bool := decide (p = «rava»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) ∧
    (standing true true = true ∧ standing true false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 2 = ["אמר", "רבא"]) ∧
    (∀ p : Person, explains p = true → p = «rava») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavaOffersAnotherReason
