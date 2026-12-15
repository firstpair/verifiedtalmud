import VerifiedTalmud.Catalog
/-! 25b:10. Rabbi Ḥiyya did not elevate a son to the priesthood on his father’s word but did elevate a brother to Levite status on his brother’s word. The Gemara objects that a brother is also a relative of his brother, just as a son is of his father. -/
namespace Talmud.ASonAndABrotherAreBothRelatives
open Catalog

def words : List String := ["ורבי", "חייא", "מאי", "שנא", "בן", "דלא", "דקרוב", "הוא", "אצל", "אביו", "אח", "נמי", "קרוב", "הוא", "אצל", "אחיו"]

abbrev chiyyaBelieves (son : Bool) : Bool := !son
abbrev relative (son brother : Bool) : Bool := son || brother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 6 = ["ורבי", "חייא", "מאי", "שנא", "בן", "דלא"]) ∧
    (chiyyaBelieves true = false ∧ chiyyaBelieves false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 10).take 6 = ["אח", "נמי", "קרוב", "הוא", "אצל", "אחיו"]) ∧
    (relative false true = true ∧ relative true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ASonAndABrotherAreBothRelatives
