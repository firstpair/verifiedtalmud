import VerifiedTalmud.Catalog
/-! 48b:15–16. Ages are counted in whole years, 11 standing for the year between eleven and twelve. After the period Rava’s presumption lets women examine; within it, not. Rabbi Shimon (ר"ש, taken as Rabbi Shimon bar Yoḥai in this baraita) lets women examine within the period too. -/
namespace Talmud.WomenExamineWithinThePeriod
open Catalog

def paragraph15 : List String := ["ולאחר", "הפרק", "דאיכא", "חזקה", "דרבא", "סמכינן", "אנשים", "ובדקי", "תוך", "הפרק", "דליכא", "חזקה", "דרבא", "לא", "סמכינן", "אנשים", "ולא", "בדקי", "נשים"]
def paragraph16 : List String := ["ר\"ש", "אומר", "אף", "תוך", "הפרק", "נשים", "בודקות", "אותן", "קסבר", "תוך", "הפרק", "כלפני", "הפרק", "ובעיא", "בדיקה", "דאי", "משתכחי", "לאחר", "הפרק", "שומא", "נינהו"]

def words : List String := paragraph15 ++ paragraph16
abbrev womenExamine (shimonView : Bool) (age : Nat) : Bool := decide (age < 11) || decide (12 ≤ age) || shimonView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["דרבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["תוך", "הפרק", "דליכא", "חזקה", "דרבא", "לא", "סמכינן"]) ∧
    (womenExamine false 11 = false ∧ womenExamine false 12 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 6 = ["אף", "תוך", "הפרק", "נשים", "בודקות", "אותן"]) ∧
    (womenExamine true 11 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenExamineWithinThePeriod
