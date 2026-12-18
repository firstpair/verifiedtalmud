import VerifiedTalmud.Catalog
/-! 12a:1. The flag says whether the size is derived from the first phrase. Why the second phrase is needed. -/
namespace Talmud.WhyAlsoSinceTheDay
open Catalog

def words : List String := ["השתא", "דנפקא", "ליה", "מלמקצה", "השמים", "ועד", "קצה", "השמים", "למן", "היום", "אשר", "ברא", "אלהים", "אדם", "על", "הארץ", "למה", "לי"]

abbrev needed2605 (derived : Bool) : Bool := !derived

theorem textualCase  :
    ((words.drop 0).take 8 = ["השתא", "דנפקא", "ליה", "מלמקצה", "השמים", "ועד", "קצה", "השמים"]) ∧
    (needed2605 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 10 = ["למן", "היום", "אשר", "ברא", "אלהים", "אדם", "על", "הארץ", "למה", "לי"]) ∧
    (needed2605 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyAlsoSinceTheDay
