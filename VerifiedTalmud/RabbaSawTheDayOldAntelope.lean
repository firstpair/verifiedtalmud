import VerifiedTalmud.Catalog
/-! 73b:2. Four parasangs, eight half-parasangs. Plain Rabba is entered as rabbah-b-nachmani by convention. The neck three parasangs and the head one and a half: nine half-parasangs together, more than Tabor’s eight. -/
namespace Talmud.RabbaSawTheDayOldAntelope
open Catalog

def words : List String := ["אמר", "רבה", "לדידי", "חזי", "לי", "אורזילא", "בר", "יומיה", "דהוה", "כהר", "תבור", "והר", "תבור", "כמה", "הוי", "ארבע", "פרסי", "ומשאכא", "דצואריה", "תלתא", "פרסי", "ובי", "מרבעתא", "דרישיה", "פרסא", "ופלגא", "רמא", "כופתא", "וסכר", "ליה", "לירדנא"]

abbrev halves (parasangs extraHalves : Nat) : Nat := 2 * parasangs + extraHalves

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 6 = ["והר", "תבור", "כמה", "הוי", "ארבע", "פרסי"]) ∧
    (halves 4 0 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 4 = ["ומשאכא", "דצואריה", "תלתא", "פרסי"]) ∧
    (halves 3 3 = 9 ∧ halves 3 3 > halves 4 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaSawTheDayOldAntelope
