import VerifiedTalmud.Catalog
/-! 39a:3. The text treats effectiveness in the field as settled. No value is assigned for the city. The model records the discussion only. Ashi poses the garden as a further conditional question. The unresolved status supplies neither an affirmative nor a negative verdict. -/
namespace Talmud.TheGardenAtTheCityEdge
open Catalog

def words : List String := ["בעיר", "ובשדה", "בשדה", "ודאי", "מעלי", "ליה", "בעיר", "מאי", "בעי", "רב", "אשי", "אם", "תימצי", "לומר", "בשדה", "גינה", "הסמוכה", "לעיר", "מאי", "תיקו:"]

inductive Place where | field | city | garden deriving DecidableEq
abbrev settled : Place → Option Bool | .field => some true | _ => none

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 6 = ["בשדה", "ודאי", "מעלי", "ליה", "בעיר", "מאי"]) ∧
    (settled .field = some true ∧ settled .city = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["בעי", "רב", "אשי"] ∧
     (words.drop 15).take 5 = ["גינה", "הסמוכה", "לעיר", "מאי", "תיקו:"]) ∧
    (settled .garden ≠ some true ∧ settled .garden ≠ some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGardenAtTheCityEdge
