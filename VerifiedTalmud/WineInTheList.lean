import VerifiedTalmud.Catalog
/-! 31a:3. Code oil as zero, honey as one and wine as two. Rav Naḥman bar Yitzḥak cites this Mishnah for the word wine. -/
namespace Talmud.WineInTheList
open Catalog

def words : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "איין", "דתנן", "רבי", "מאיר", "אומר", "שמן", "תחלה", "לעולם", "וחכ\"א", "אף", "הדבש", "ר\"ש", "שזורי", "אומר", "אף", "היין", "מכלל", "דת\"ק", "סבר", "יין", "לא", "אימא", "רבי", "שמעון", "שזורי", "אומר", "יין"]

abbrev item (p : Person) : Option Nat := if p = «rabbi-meir» then some 0 else if p = «rabbi-shimon-shezuri» then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 1 = ["מאיר"]) else
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 28).take 2 = ["שמעון", "שזורי"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 7).take 6 = ["רבי", "מאיר", "אומר", "שמן", "תחלה", "לעולם"]) ∧
    (item «rabbi-meir» = some 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     (words.drop 27).take 5 = ["רבי", "שמעון", "שזורי", "אומר", "יין"]) ∧
    (item «rabbi-shimon-shezuri» = some 2 ∧ item «rabbi-shimon-shezuri» ≠ item «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineInTheList
