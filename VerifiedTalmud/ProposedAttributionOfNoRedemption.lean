import VerifiedTalmud.Catalog
/-! 44b:13. In the discussion of produce and gold dinars, retain the negation as part of the proposed attribution. Compare personal names after removing the differently prefixed titles. The supporting argument continues beyond the excerpt. -/
namespace Talmud.ProposedAttributionOfNoRedemption
open Catalog

def words : List String := ["תסתיים", "דרבי", "יוחנן", "הוא", "דאמר", "אין", "מחללין", "דאמר", "רבי", "יוחנן"]

abbrev speaker := (words.drop 1).take 2
abbrev ruling := (words.drop 5).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["תסתיים", "דרבי", "יוחנן", "הוא", "דאמר", "אין", "מחללין"]) ∧
    (speaker = ["דרבי","יוחנן"] ∧ ruling = ["אין","מחללין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 3 = ["דאמר", "רבי", "יוחנן"]) ∧
    (speaker.drop 1 = words.drop 9 ∧ words.drop 9 = ["יוחנן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProposedAttributionOfNoRedemption
