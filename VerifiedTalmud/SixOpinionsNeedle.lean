import VerifiedTalmud.Catalog
/-! 48b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SixOpinionsNeedle
open Catalog

def words : List String := ["אתמר", "מחט", "שנמצאת", "בריאה", "רבי", "יוחנן", "ורבי", "אלעזר", "ורבי", "חנינא", "מכשרי", "רבי", "שמעון", "בן", "לקיש", "ורבי", "מני", "בר", "פטיש", "ורבי", "שמעון", "בן", "אליקים", "טרפי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["רבי", "יוחנן"] else
  if p = «rabbi-elazar-b-pedat» then atWords ["ורבי", "אלעזר"] else
  if p = «rabbi-chanina-b-chama» then atWords ["ורבי", "חנינא"] else
  if p = «rabbi-shimon-b-lakish» then atWords ["רבי", "שמעון", "בן", "לקיש"] else
  []

theorem premise :
    witness «rabbi-yochanan-b-napacha» = [4] ∧
    witness «rabbi-elazar-b-pedat» = [6] ∧
    witness «rabbi-chanina-b-chama» = [8] ∧
    atWords ["מחט", "שנמצאת", "בריאה"] = [1] ∧
    atWords ["רבי", "יוחנן", "ורבי", "אלעזר", "ורבי", "חנינא", "מכשרי"] = [4] := by decide

theorem analysis :
    witness «rabbi-shimon-b-lakish» = [11] ∧
    atWords ["רבי", "שמעון", "בן", "לקיש", "ורבי", "מני", "בר", "פטיש", "ורבי", "שמעון", "בן", "אליקים", "טרפי"] = [11] := by decide

end Talmud.SixOpinionsNeedle
