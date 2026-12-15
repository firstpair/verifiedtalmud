import VerifiedTalmud.Catalog
/-! 99b:14–15. Her marriage contract was four hundred dinars, sold in four sales of one hundred; the last plot was worth one hundred and a dinar, so only the last sale is void. The flag marks small separate tracts that could not be sold as one unit. Then each sale stands alone and only the last one is voided. -/
namespace Talmud.FourHundredAndSeparateTracts
open Catalog

def paragraph14 : List String := ["תא", "שמע", "היתה", "כתובתה", "ארבע", "מאות", "זוז", "מכרה", "לזה", "במנה", "ולזה", "במנה", "ולאחרון", "שוה", "מנה", "ודינר", "במנה", "של", "אחרון", "בטל", "ושל", "כולן", "מכרן", "קיים"]
def paragraph15 : List String := ["אמר", "רב", "שישא", "בריה", "דרב", "אידי", "בקטיני:"]

def words : List String := paragraph14 ++ paragraph15
abbrev lastVoid (worth price : Nat) : Bool := decide (price < worth)
abbrev voidedSales (separateTracts : Bool) (sales : Nat) : Nat := if separateTracts then 1 else sales

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 24).take 6 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase  :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 2).take 5 = ["היתה", "כתובתה", "ארבע", "מאות", "זוז"]) ∧
    (100 + 100 + 100 + 100 = 400 ∧ lastVoid 101 100 = true ∧ lastVoid 100 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 26).take 4 = ["שישא", "בריה", "דרב", "אידי"]) ∧
    (voidedSales true 4 = 1 ∧ voidedSales false 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourHundredAndSeparateTracts
