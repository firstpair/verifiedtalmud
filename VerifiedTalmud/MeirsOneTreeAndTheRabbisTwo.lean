import VerifiedTalmud.Catalog
/-! 81b:1. Use the counts attached to the questions about bringing first fruits without reciting. They are not general thresholds for ownership. As in the aligned explanation, let ownership alone determine both bringing and recitation. Neither value explains bringing without recitation. -/
namespace Talmud.MeirsOneTreeAndTheRabbisTwo
open Catalog

def words : List String := ["מאי", "טעמא", "דר\"מ", "באילן", "אחד", "ומ\"ט", "דרבנן", "בשני", "אילנות", "אמר", "לו", "דבר", "שהראשונים", "לא", "אמרו", "בו", "טעם", "תשאלני", "בבית", "המדרש", "כדי", "לביישני"]

abbrev teacher := «rabbi-meir»
abbrev queried (meir : Bool) := if meir then 1 else 2
abbrev ordinary (owns : Bool) := (owns,owns)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["דר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 9 = ["מאי", "טעמא", "דר\"מ", "באילן", "אחד", "ומ\"ט", "דרבנן", "בשני", "אילנות"]) ∧
    (teacher = «rabbi-meir» ∧ queried true + 1 = queried false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 6 = ["דבר", "שהראשונים", "לא", "אמרו", "בו", "טעם"]) ∧
    (ordinary o ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MeirsOneTreeAndTheRabbisTwo
