import VerifiedTalmud.Catalog
/-! 87b:15. Rav Pappa’s proposal continues on 88a. With a different single witness to each payment, only one saw the second event. Rav Sheisha objects to combining the accounts. Rav Sheisha adds the original witness at the second payment. This resolves the witness-count issue alone, before Rav Ashi’s separate objection. -/
namespace Talmud.TheWitnessesToTwoPayments
open Catalog

def words : List String := ["אמר", "רב", "פפא"]

abbrev joint287 (firstReturns : Bool) := 1 + firstReturns.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "פפא"]) ∧
    (joint287 false < 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "פפא"]) ∧
    (joint287 b = 2 ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheWitnessesToTwoPayments
