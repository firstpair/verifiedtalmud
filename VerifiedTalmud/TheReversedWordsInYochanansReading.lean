import VerifiedTalmud.Catalog
/-! 16b:14. Yoḥanan contrasts the same two words in reverse order. The calculation compares the Hebrew tokens directly. Both temporal clauses end with the same expression. The day clause inserts the negation. This records the interpretation in the passage. -/
namespace Talmud.TheReversedWordsInYochanansReading
open Catalog

def words : List String := ["ור'", "יוחנן", "א\"כ", "נכתוב", "קרא", "גבר", "הורה", "מאי", "הורה", "גבר", "לילה", "ניתן", "להריון", "ויום", "לא", "ניתן", "להריון"]

abbrev proposed := (words.drop 5).take 2
abbrev actual := (words.drop 8).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ור'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["גבר", "הורה", "מאי", "הורה", "גבר"]) ∧
    (proposed.reverse = actual ∧ proposed ≠ actual) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["לילה", "ניתן", "להריון", "ויום", "לא", "ניתן", "להריון"]) ∧
    ((words.drop 11).take 2 = words.drop 15 ∧ words[14]? = some "לא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheReversedWordsInYochanansReading
