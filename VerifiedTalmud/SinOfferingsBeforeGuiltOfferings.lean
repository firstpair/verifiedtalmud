import VerifiedTalmud.Catalog
/-! 90b:10–11. The first flag marks a sin offering, the second the leper’s guilt offering, which comes first because it makes him fit. Guilt offerings are rams in their second year worth two silver shekels, except a nazirite’s and a leper’s, which are yearlings with no minimum value (written 0). -/
namespace Talmud.SinOfferingsBeforeGuiltOfferings
open Catalog

def paragraph10 : List String := ["מתני׳", "כל", "החטאות", "שבתורה", "קודמות", "לאשמות", "חוץ", "מאשם", "מצורע", "מפני", "שהוא", "בא", "על", "הכשר"]
def paragraph11 : List String := ["כל", "האשמות", "שבתורה", "באין", "בני", "שתים", "ובאין", "בכסף", "שקלים", "חוץ", "מאשם", "נזיר", "ואשם", "מצורע", "שהן", "באין", "בני", "שנתן", "ואין", "באין", "בכסף", "שקלים"]

def words : List String := paragraph10 ++ paragraph11
abbrev sinFirst (isSinOffering lepersGuilt : Bool) := isSinOffering && !lepersGuilt
abbrev ageYears (naziriteOrLeper : Bool) : Nat := if naziriteOrLeper then 1 else 2
abbrev minShekels (naziriteOrLeper : Bool) : Nat := if naziriteOrLeper then 0 else 2

theorem textualCase (l : Bool) :
    ((words.drop 1).take 8 = ["כל", "החטאות", "שבתורה", "קודמות", "לאשמות", "חוץ", "מאשם", "מצורע"]) ∧
    (sinFirst true false = true ∧ sinFirst true true = false ∧ sinFirst false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    ((words.drop 17).take 6 = ["באין", "בני", "שתים", "ובאין", "בכסף", "שקלים"]) ∧
    (ageYears false = 2 ∧ ageYears true = 1 ∧ minShekels false = 2 ∧ minShekels true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingsBeforeGuiltOfferings
