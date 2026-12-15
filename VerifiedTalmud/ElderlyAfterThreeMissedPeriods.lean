import VerifiedTalmud.Catalog
/-! 9a:20. The number counts missed periods; the flag says she is near old age, which Rav Yehuda defines as when her friends call her old. Three periods suffice. Rabbi Shimon of the cited baraita is taken to be Rabbi Shimon bar Yoḥai. Without the condition of nearness to old age, missed periods do not make her elderly. -/
namespace Talmud.ElderlyAfterThreeMissedPeriods
open Catalog

def words : List String := ["איזו", "היא", "זקנה", "כל", "שעברו", "עליה", "שלש", "עונות", "[סמוך", "לזקנתה]", "היכי", "דמי", "סמוך", "לזקנתה", "אמר", "רב", "יהודה", "כל", "שחברותיה", "אומרות", "עליה", "זקנה", "היא", "ורבי", "שמעון", "אומר"]

abbrev elderly (missedCycles : Nat) (nearOldAge : Bool) : Bool := nearOldAge && missedCycles ≥ 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 2 = ["רב", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 5 = ["כל", "שעברו", "עליה", "שלש", "עונות"]) ∧
    (elderly n true = true ↔ n ≥ 3) := by
  refine ⟨by decide, ?_⟩
  simp [elderly]

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 6 = ["כל", "שחברותיה", "אומרות", "עליה", "זקנה", "היא"]) ∧
    (elderly 3 false = false ∧ elderly 3 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElderlyAfterThreeMissedPeriods
