import VerifiedTalmud.Catalog
/-! 39a:12. The flag marks slaughter of a sacrificial animal inside the Temple. On this reading of Rabbi Yose in the mishna, that case is difficult for Rabbi Shimon ben Lakish. Slaughter outside, of a non-sacred animal, is difficult for Rabbi Yoḥanan; each Amora faces one of the two cases. -/
namespace Talmud.InsideForLakishOutsideForYochanan
open Catalog

def words : List String := ["פנים", "קשיא", "לר\"ש", "בן", "לקיש", "חוץ", "קשיא", "לרבי", "יוחנן"]

abbrev difficultyFor (insideCase : Bool) : Person := if insideCase then «rabbi-shimon-b-lakish» else «rabbi-yochanan-b-napacha»
abbrev troubled (insideCase : Bool) (p : Person) : Bool := decide (difficultyFor insideCase = p)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["פנים", "קשיא", "לר\"ש", "בן", "לקיש"]) ∧
    (difficultyFor true = «rabbi-shimon-b-lakish» ∧ troubled true «rabbi-shimon-b-lakish» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["חוץ", "קשיא", "לרבי", "יוחנן"]) ∧
    (difficultyFor false = «rabbi-yochanan-b-napacha» ∧ troubled false «rabbi-yochanan-b-napacha» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InsideForLakishOutsideForYochanan
