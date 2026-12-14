import VerifiedTalmud.Catalog
/-! 159b:15. The first flag says the seller sold “the property of the house of bar Sisin”, the second that the parcel is called by that name. When both hold, the burden of showing it is not bar Sisin’s falls on the seller’s side. His presumption of ownership is treated like a deed, and one who holds a deed is told: ratify your document and then be established in the property. The first flag says he holds the deed, the second that it is ratified. -/
namespace Talmud.BarSisinBurdenAndDeed
open Catalog

def words : List String := ["דרב", "נחמן", "אדרב", "נחמן", "לא", "קשיא", "הכא", "כיון", "דאמר", "ליה", "דבי", "בר", "סיסין", "ומיקריא", "דבי", "בר", "סיסין", "עליה", "דידיה", "רמיא", "לגלויי", "דלאו", "דבי", "בר", "סיסין", "היא", "הכא", "לא", "יהא", "אלא", "דנקיט", "שטרא", "מי", "לא", "אמרינן", "ליה", "קיים", "שטרך", "וקום", "בנכסי:"]

abbrev mustProve (sellerNamedIt fieldCalledSo : Bool) : Bool := sellerNamedIt && fieldCalledSo
abbrev collects (holdsDeed ratified : Bool) : Bool := holdsDeed && ratified

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["דרב", "נחמן", "אדרב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 8 = ["ומיקריא", "דבי", "בר", "סיסין", "עליה", "דידיה", "רמיא", "לגלויי"]) ∧
    (mustProve true true = true ∧ mustProve s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 32).take 7 = ["מי", "לא", "אמרינן", "ליה", "קיים", "שטרך", "וקום"]) ∧
    (collects h false = false ∧ collects true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BarSisinBurdenAndDeed
