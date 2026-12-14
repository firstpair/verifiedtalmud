import VerifiedTalmud.Catalog
/-! 96b:1. A true flag selects Rabbi Shimon’s view and a false flag the first view of the mishnah. The model records only the outcome of each view for the stated cases. -/
namespace Talmud.NineYearOldYavam
open Catalog

def words : List String := ["מתני׳", "בן", "ט'", "שנים", "ויום", "אחד", "שבא", "על", "יבמתו", "ואח\"כ", "בא", "עליה", "אחיו", "שהוא", "בן", "ט'", "שנים", "ויום", "אחד", "פוסל", "על", "ידו", "ר\"ש", "אומר", "לא", "פוסל", "בן", "ט'", "שנים", "ויום", "אחד", "שבא", "על", "יבמתו", "ואח\"כ", "בא", "על", "צרתה", "פוסל", "על", "ידי", "עצמו", "רבי", "שמעון", "אומר", "לא", "פוסל:"]

abbrev disqualifies (shimon : Bool) := !shimon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 42).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 3 = ["פוסל", "על", "ידו"]) ∧
    (disqualifies s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 4 = ["רבי", "שמעון", "אומר", "לא"]) ∧
    (disqualifies s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NineYearOldYavam
