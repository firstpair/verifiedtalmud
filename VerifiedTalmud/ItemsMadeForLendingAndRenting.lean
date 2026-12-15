import VerifiedTalmud.Catalog
/-! 52b:1. The first flag says the items are of a kind made to be lent or rented, the second that he claims to have bought them. Rav Huna bar Avin sent that he is not believed. For items not made for lending or renting, his claim of purchase stands. -/
namespace Talmud.ItemsMadeForLendingAndRenting
open Catalog

def words : List String := ["כדשלח", "רב", "הונא", "בר", "אבין", "דברים", "העשוין", "להשאיל", "ולהשכיר", "ואמר", "לקוחין", "הן", "בידי", "אינו", "נאמן", "קשיא:"]

abbrev trusted (lentOrRented claimsBought : Bool) : Bool := !(lentOrRented && claimsBought)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-avin» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-avin» = true ∧
     (words.drop 5).take 4 = ["דברים", "העשוין", "להשאיל", "ולהשכיר"]) ∧
    (trusted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna-b-avin» = true ∧
     (words.drop 9).take 4 = ["ואמר", "לקוחין", "הן", "בידי"]) ∧
    (trusted false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ItemsMadeForLendingAndRenting
