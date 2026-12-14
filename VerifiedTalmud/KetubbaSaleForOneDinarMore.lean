import VerifiedTalmud.Catalog
/-! 98b:8–10. A maneh is one hundred dinars: she sold land worth a maneh and a dinar for a maneh, one dinar too little. The model subtracts the price from the worth. The flags mark a sale below value and a sale for her marriage contract. He says the sale is void because she sold cheaply, an error in the sale itself. -/
namespace Talmud.KetubbaSaleForOneDinarMore
open Catalog

def paragraph8 : List String := ["ת\"ש", "היתה", "כתובתה", "מנה", "ומכרה", "שוה", "מנה", "ודינר", "במנה", "מכרה", "בטל"]
def paragraph9 : List String := ["מאי", "לאו", "דזבין", "שוה", "מנה", "ודינר", "במנה", "ודינר", "ומאי", "במנה", "מנה", "שלה", "ומאי", "אפי'", "אפי'", "היא", "אומרת", "אחזיר", "את", "הדינר", "ליורשים", "בדינר", "מקרקעי", "וקתני", "מכרה", "בטל"]
def paragraph10 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "נתן", "לא", "בדאוזיל"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev excess (worth price : Nat) : Nat := worth - price
abbrev saleVoid (soldCheap forKetubba : Bool) := soldCheap && forKetubba

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 38).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  false

theorem textualCase (p d : Nat) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 4).take 5 = ["ומכרה", "שוה", "מנה", "ודינר", "במנה"]) ∧
    (excess (100 + 1) 100 = 1 ∧ excess (p + d) p = d) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

theorem consequence (k : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 43).take 2 = ["לא", "בדאוזיל"]) ∧
    (saleVoid true true = true ∧ saleVoid false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KetubbaSaleForOneDinarMore
