import VerifiedTalmud.Catalog
/-! 28b:8–9. Materials: 0 metal, 1 wood, 2 earthenware. Rabbi’s generalization and detail admit only what resembles gold, namely metal. His amplification and restriction include everything except earthenware, so wood is fit. -/
namespace Talmud.MaterialsForTheCandelabrum
open Catalog

def paragraph8 : List String := ["רבי", "דריש", "כללי", "ופרטי", "(שמות", "כה,", "לא)", "ועשית", "מנורת", "כלל", "זהב", "טהור", "פרט", "מקשה", "תיעשה", "המנורה", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "של", "מתכת", "אף", "כל", "של", "מתכת"]
def paragraph9 : List String := ["ר'", "יוסי", "בר'", "יהודה", "דריש", "ריבויי", "ומיעוטי", "ועשית", "מנורת", "ריבה", "זהב", "טהור", "מיעט", "מקשה", "תיעשה", "המנורה", "חזר", "וריבה", "ריבה", "ומיעט", "וריבה", "ריבה", "הכל", "ומאי", "רבי", "רבי", "כל", "מילי", "ומאי", "מיעט", "מיעט", "של", "חרס"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitMaterial (material : Nat) (rabbiView : Bool) : Bool := if rabbiView then material == 0 else material ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 37).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 18).take 9 = ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]) ∧
    (fitMaterial 0 true = true ∧ fitMaterial 1 true = false ∧ fitMaterial 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 57).take 7 = ["ריבה", "הכל", "ומאי", "רבי", "רבי", "כל", "מילי"] ∧
     (words.drop 66).take 3 = ["מיעט", "של", "חרס"]) ∧
    (fitMaterial 1 false = true ∧ fitMaterial 0 false = true ∧ fitMaterial 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaterialsForTheCandelabrum
