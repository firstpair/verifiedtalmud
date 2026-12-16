import VerifiedTalmud.Catalog
/-! 16b:17. The passage about Mordecai under Ahasuerus contrasts majority support with unanimity. Use a strict numerical majority. Some members withdrew. This gives an arithmetic lower bound without estimating the actual council size. -/
namespace Talmud.AProperMajorityForMordecai
open Catalog

def words : List String := ["כי", "מרדכי", "היהודי", "משנה", "למלך", "אחשורוש", "וגדול", "ליהודים", "ורצוי", "לרוב", "אחיו", "לרוב", "אחיו", "ולא", "לכל", "אחיו", "מלמד", "שפירשו", "ממנו", "מקצת", "סנהדרין"]

abbrev majority695 (support total : Nat) := total < 2*support ∧ support < total

def inPassage (p : Person) : Bool :=
  if p = «mordekhai» then decide ((words.drop 1).take 1 = ["מרדכי"]) else
  if p = «ahasuerus» then decide ((words.drop 5).take 1 = ["אחשורוש"]) else
  false

theorem textualCase (s n : Nat) :
    (inPassage «mordekhai» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 8).take 8 = ["ורצוי", "לרוב", "אחיו", "לרוב", "אחיו", "ולא", "לכל", "אחיו"]) ∧
    (majority695 s n → 0 < n-s ∧ n-s < s) := by
  refine ⟨by decide, ?_⟩
  unfold majority695
  omega

theorem consequence (s n : Nat) :
    (inPassage «mordekhai» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 16).take 5 = ["מלמד", "שפירשו", "ממנו", "מקצת", "סנהדרין"]) ∧
    ((majority695 s n → 3 ≤ n) ∧ majority695 2 3) := by
  refine ⟨by decide, ?_⟩
  unfold majority695
  omega

end Talmud.AProperMajorityForMordecai
