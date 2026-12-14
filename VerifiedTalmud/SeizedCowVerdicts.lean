import VerifiedTalmud.Catalog
/-! 84b:8. A true value means that the seizure of the orphans’ cow stands, a false value that it must be returned. Record each sage’s own ruling. Rabbi Yoḥanan’s closing remark acknowledges the disagreement of his colleague. -/
namespace Talmud.SeizedCowVerdicts
open Catalog

def words : List String := ["קריביה", "דר'", "יוחנן", "תפוס", "פרה", "דיתמי", "מסימטא", "אתו", "לקמיה", "דר'", "יוחנן", "אמר", "להו", "שפיר", "תפסתוה", "אתו", "לקמיה", "דרבי", "שמעון", "בן", "לקיש", "אמר", "להו", "זילו", "אהדור", "אתו", "לקמיה", "דרבי", "יוחנן", "אמר", "להו", "מה", "אעשה", "שכנגדי", "חלוק", "עלי"]

abbrev verdict (p : Person) : Option Bool := if p = «rabbi-yochanan-b-napacha» then some true else if p = «rabbi-shimon-b-lakish» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 20).take 1 = ["לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 4 = ["אמר", "להו", "שפיר", "תפסתוה"]) ∧
    (verdict «rabbi-yochanan-b-napacha» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 4 = ["אמר", "להו", "זילו", "אהדור"] ∧
     (words.drop 31).take 5 = ["מה", "אעשה", "שכנגדי", "חלוק", "עלי"]) ∧
    (verdict «rabbi-shimon-b-lakish» = some false ∧ verdict «rabbi-yochanan-b-napacha» ≠ verdict «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeizedCowVerdicts
