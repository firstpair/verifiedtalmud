import VerifiedTalmud.Catalog
/-! 94a:16. The tentative reading limits disagreement to street edges obstructed by stakes. Read the breached courtyard as establishing disagreement even without stakes. -/
namespace Talmud.StakesAndTheSidesOfTheStreet
open Catalog

def words : List String := ["וליפלוג", "בצידי", "רשות", "הרבים", "בעלמא", "אי", "איפליגו", "בצידי", "רשות", "הרבים", "בעלמא", "הוה", "אמרינן", "כי", "פליגי", "רבנן", "עליה", "דרבי", "אליעזר", "הני", "מילי", "היכא", "דאיכא", "חיפופי", "אבל", "היכא", "דליכא", "חיפופי", "אימא", "מודו", "ליה", "קא", "משמע", "לן"]

abbrev dispute (restricted stakes : Bool) := !restricted || stakes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 6 = ["כי", "פליגי", "רבנן", "עליה", "דרבי", "אליעזר"] ∧
     (words.drop 21).take 3 = ["היכא", "דאיכא", "חיפופי"] ∧
     (words.drop 25).take 6 = ["היכא", "דליכא", "חיפופי", "אימא", "מודו", "ליה"]) ∧
    (dispute true s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 10 = ["אבל", "היכא", "דליכא", "חיפופי", "אימא", "מודו", "ליה", "קא", "משמע", "לן"]) ∧
    (dispute false s ≠ dispute true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StakesAndTheSidesOfTheStreet
