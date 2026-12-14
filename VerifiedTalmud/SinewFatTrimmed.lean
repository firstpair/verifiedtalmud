import VerifiedTalmud.Catalog
/-! 92b:7. A true flag marks the fat level with the thigh and a false flag the fat below it. Rabbi Yehuda trims level with the thigh. -/
namespace Talmud.SinewFatTrimmed
open Catalog

def words : List String := ["ואלא", "חלבו", "דגיד", "הא", "מיפלג", "פליגי", "בה", "דתניא", "גיד", "הנשה", "מחטט", "אחריו", "בכל", "מקום", "שהוא", "וחותך", "שמנו", "מעיקרו", "דברי", "ר\"מ", "רבי", "יהודה", "אומר", "גוממו", "עם", "השופי"]

abbrev meirCuts (_surface : Bool) := true
abbrev yehudaCuts (surface : Bool) := surface

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 3 = ["וחותך", "שמנו", "מעיקרו"]) ∧
    (meirCuts s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 3 = ["גוממו", "עם", "השופי"]) ∧
    (meirCuts s ≠ yehudaCuts s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SinewFatTrimmed
