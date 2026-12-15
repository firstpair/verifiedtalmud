import VerifiedTalmud.Catalog
/-! 6b:15. Rava’s opening specifies one maneh for a third party. The commitment follows on Kiddushin 7a. Assume the express commitment in 7a:1. Delivery means compliance with the designated payment and direct means personal receipt by the woman. -/
namespace Talmud.RavasPaymentToANamedThirdParty
open Catalog

def words : List String := ["אמר", "רבא", "תן", "מנה", "לפלוני"]

abbrev speaker := «rava»
abbrev meets (directRequired delivered direct : Bool) := delivered && (!directRequired || direct)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "תן", "מנה", "לפלוני"]) ∧
    (speaker = «rava» ∧ words.drop 2 = ["תן","מנה","לפלוני"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["תן", "מנה", "לפלוני"]) ∧
    (meets false d r ≠ meets true d r ↔ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.RavasPaymentToANamedThirdParty
