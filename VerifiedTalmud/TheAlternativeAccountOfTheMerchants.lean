import VerifiedTalmud.Catalog
/-! 91b:1. In a two-option model their presence leaves the husband as an alternative unless independently excluded. Model a defeater for this statement without deciding what actually occurred. -/
namespace Talmud.TheAlternativeAccountOfTheMerchants
open Catalog

def words : List String := ["אהלויי", "דהוו", "הכא", "האידנא", "אי", "אנת", "לא", "דילמא", "מנהון", "אמר", "רב", "נחמן", "עיניה", "נתנה", "באחר", "ולית", "בה", "מששא", "במלה"]

abbrev uniqueAccount (husband merchants : Bool) := !husband && merchants
abbrev sufficientAlone (claim suspected : Bool) := claim && !suspected

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["אי", "אנת", "לא", "דילמא", "מנהון"]) ∧
    (uniqueAccount h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 10 = ["אמר", "רב", "נחמן", "עיניה", "נתנה", "באחר", "ולית", "בה", "מששא", "במלה"]) ∧
    (sufficientAlone c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheAlternativeAccountOfTheMerchants
