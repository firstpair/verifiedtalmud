import VerifiedTalmud.Catalog
/-! 79b:18. For the deer sire and goat dam, none records unresolved paternal relevance. Leave the actual ground of disagreement open. A shared function of equal information returns equal outcomes. -/
namespace Talmud.SharedDoubtAboutTheDeerSire
open Catalog

def words : List String := ["לעולם", "בצבי", "הבא", "על", "התיישה", "וילדה", "ור\"א", "נמי", "ספוקי", "מספקא", "ליה", "אי", "חוששין", "לזרע", "האב", "או", "לא", "וכיון", "דלרבנן", "מספקא", "להו", "ולרבי", "אליעזר", "מספקא", "ליה", "במאי", "פליגי"]

abbrev paternal : Option Bool := none
abbrev sages : Option Bool := none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["ולרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 11 = ["ור\"א", "נמי", "ספוקי", "מספקא", "ליה", "אי", "חוששין", "לזרע", "האב", "או", "לא"]) ∧
    (paternal ≠ some true ∧ paternal ≠ some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (rule : Option Bool → Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 10 = ["וכיון", "דלרבנן", "מספקא", "להו", "ולרבי", "אליעזר", "מספקא", "ליה", "במאי", "פליגי"]) ∧
    (rule paternal = rule sages) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.SharedDoubtAboutTheDeerSire
