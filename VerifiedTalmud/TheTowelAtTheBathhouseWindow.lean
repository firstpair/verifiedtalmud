import VerifiedTalmud.Catalog
/-! 88a:2. In this comparison the window involves neither taking home nor handing over. Keep the stated concern about attendants fixed across both readings. The aligned account contrasts carrying the towel home oneself with the earlier view. No permission to hand it to attendants is inferred. -/
namespace Talmud.TheTowelAtTheBathhouseWindow
open Catalog

def words : List String := ["ומסתפגין", "באלונטית", "מאי", "היא", "דתניא", "מסתפג", "אדם", "באלונטית", "ומניחה", "בחלון", "ולא", "ימסרנה", "לאוליירין", "מפני", "שחשודין", "על", "אותו", "דבר", "ר\"ש", "אומר", "אף", "מביאה", "בידו", "לתוך", "ביתו"]

abbrev towel1397 (shimon home attendant : Bool) := !attendant && (!home || shimon)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 10 = ["ומניחה", "בחלון", "ולא", "ימסרנה", "לאוליירין", "מפני", "שחשודין", "על", "אותו", "דבר"]) ∧
    (towel1397 s false false = true ∧ towel1397 s false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 7 = ["ר\"ש", "אומר", "אף", "מביאה", "בידו", "לתוך", "ביתו"]) ∧
    (towel1397 true h a ≠ towel1397 false h a ↔ h = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.TheTowelAtTheBathhouseWindow
