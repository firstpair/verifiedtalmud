import VerifiedTalmud.Catalog
/-! 21b:5. The first flag marks the words “according to the ordinance”, the second a rite taken from the bird sin offering. He reads the words as the ordinance written for the bird sin offering. “Just as there” opens an analogy from the bird sin offering; the paragraph gives only its beginning. -/
namespace Talmud.BirdOrdinanceForTheBurntOffering
open Catalog

def words : List String := ["רבי", "אלעזר", "ברבי", "שמעון", "אומר", "(ויקרא", "ה,", "י)", "כמשפט", "כמשפט", "חטאת", "העוף", "מה", "להלן"]

abbrev likeBirdSinOffering (ordinanceWritten sameRite : Bool) : Bool := ordinanceWritten && sameRite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 0).take 4 = ["רבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 8).take 4 = ["כמשפט", "כמשפט", "חטאת", "העוף"]) ∧
    (likeBirdSinOffering true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 12).take 2 = ["מה", "להלן"]) ∧
    (likeBirdSinOffering true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdOrdinanceForTheBurntOffering
