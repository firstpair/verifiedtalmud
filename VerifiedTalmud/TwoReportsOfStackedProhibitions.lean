import VerifiedTalmud.Catalog
/-! 23b:7–8. Compare the two negative phrases about altar portions in the report of Rabbi Shimon. Assume independent prerequisites for the additional prohibition. Preserve both reports about sacrificial food. -/
namespace Talmud.TwoReportsOfStackedProhibitions
open Catalog

def paragraph7 : List String := ["והא", "תניא", "ר\"ש", "אומר", "אין", "פיגול", "בעולין", "ואין", "נותר", "בעולין"]
def paragraph8 : List String := ["אלא", "תנאי", "היא", "ואליבא", "דר\"ש", "דאיכא", "דאמרי", "בקדשים", "איסור", "חל", "על", "איסור", "וא\"ד", "בקדשים", "נמי", "אין", "איסור", "חל", "על", "איסור"]

def words : List String := paragraph7 ++ paragraph8
abbrev applies (allowAdditional prior : Bool) := !prior || allowAdditional

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 8 = ["ר\"ש", "אומר", "אין", "פיגול", "בעולין", "ואין", "נותר", "בעולין"]) ∧
    (paragraph7.drop 4 = ["אין","פיגול","בעולין","ואין","נותר","בעולין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 5 = ["אלא", "תנאי", "היא", "ואליבא", "דר\"ש"] ∧
     (words.drop 17).take 5 = ["בקדשים", "איסור", "חל", "על", "איסור"] ∧
     (words.drop 23).take 7 = ["בקדשים", "נמי", "אין", "איסור", "חל", "על", "איסור"]) ∧
    (applies true p ≠ applies false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoReportsOfStackedProhibitions
