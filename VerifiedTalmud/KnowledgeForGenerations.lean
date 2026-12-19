import VerifiedTalmud.Catalog
/-! 2b:1. No. Knowledge for generations. -/
namespace Talmud.KnowledgeForGenerations
open Catalog

def words : List String := ["כולהו", "כרבה", "לא", "אמרי", "ההוא", "ידיעה", "לדורות", "היא"]

abbrev generations4136 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["כרבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 4 = ["כולהו", "כרבה", "לא", "אמרי"]) ∧
    (generations4136 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 4 = ["ההוא", "ידיעה", "לדורות", "היא"]) ∧
    (generations4136 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnowledgeForGenerations
