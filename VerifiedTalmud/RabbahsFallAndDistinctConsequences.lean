import VerifiedTalmud.Catalog
/-! 54a:1. The second coordinate records acquisition. The first counts only categories of damages expressly listed here for each example. Rabbah’s accidental fall provides a counterexample to an inference from liability to acquisition. -/
namespace Talmud.RabbahsFallAndDistinctConsequences
open Catalog

def words : List String := ["ישן", "לא", "קנה", "ביבמתו", "אלא", "בנתקע", "והא", "אמר", "רבה", "נפל", "מן", "הגג", "ונתקע", "חייב", "בארבעה", "דברים", "וביבמתו", "לא", "קנה"]

abbrev acquisition (fall : Bool) := if fall then (4,false) else (0,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["ישן", "לא", "קנה", "ביבמתו"] ∧
     (words.drop 16).take 3 = ["וביבמתו", "לא", "קנה"]) ∧
    ((acquisition false).2 = false ∧ (acquisition true).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 9 = ["אמר", "רבה", "נפל", "מן", "הגג", "ונתקע", "חייב", "בארבעה", "דברים"]) ∧
    ((acquisition true).1 = 4 ∧ (acquisition true).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbahsFallAndDistinctConsequences
