import VerifiedTalmud.Catalog
/-! 10b:1. Rav Ashi’s reply begins on 10a. The first field tracks whether the Babylonian treatment achieves the comparison level of cleanliness. Rav Ashi says the stone would remove the trace. The result therefore fails to distinguish the two original cloths. -/
namespace Talmud.TheStoneAndTheLostTrace
open Catalog

def words : List String := ["גיהוץ", "שלנו", "ככיבוס", "שלהם", "ואי", "אמרת", "ניעבד", "גיהוץ", "מעברא", "ליה", "חומרתא"]

abbrev result636 (stone trace : Bool) := (stone,trace && !stone)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["גיהוץ", "שלנו"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["גיהוץ", "שלנו", "ככיבוס", "שלהם"]) ∧
    ((result636 s t).1 = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["ואי", "אמרת", "ניעבד", "גיהוץ", "מעברא", "ליה", "חומרתא"]) ∧
    (result636 s true = result636 s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheStoneAndTheLostTrace
