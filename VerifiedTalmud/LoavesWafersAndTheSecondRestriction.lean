import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoExclusionsForTheOvenOffering
/-! 75a:18. Represent loaves and wafers as two forms of the oven offering. Count one independent exclusion per form from the general pouring requirement. Assume each restriction is necessary and the pair is sufficient. The count of forms must then be two, the feature Rabba assigns to the oven offering. -/
namespace Talmud.LoavesWafersAndTheSecondRestriction
open Catalog

def words : List String := ["אוציא", "את", "החלות", "ולא", "אוציא", "את", "הרקיקין", "תלמוד", "לומר", "היא", "מאי", "תלמודא", "אימא", "להוציא", "מנחת", "כהנים"]

def context75bp1 : List String := ["אמר", "רבה", "איזהו", "דבר", "שצריך", "שני", "מיעוטין", "הוי", "אומר", "זו", "מנחת", "מאפה:"]
def context75ap17 : List String := ["(ויקרא", "ב,", "ו)", "ויצקת", "שמן", "מנחה", "לרבות", "כל", "המנחות", "ליציקה", "יכול", "שאני", "מרבה", "אף", "מנחת", "מאפה", "תלמוד", "לומר", "עליה", "שמן"]
def stillIncluded (forms exclusions : Nat) := forms - exclusions
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context75bp1.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (n : Nat) :
    ((words.drop 0).take 7 = ["אוציא", "את", "החלות", "ולא", "אוציא", "את", "הרקיקין"] ∧
     (words.drop 7).take 3 = ["תלמוד", "לומר", "היא"]) ∧
    (((context75ap17.drop 10).take 10 = ["יכול", "שאני", "מרבה", "אף", "מנחת", "מאפה", "תלמוד", "לומר", "עליה", "שמן"]) ∧ ((stillIncluded 2 n = 1 ↔ n = 1) ∧ (stillIncluded 2 n = 0 ↔ TwoExclusionsForTheOvenOffering.enough2069 1 1 n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold stillIncluded TwoExclusionsForTheOvenOffering.enough2069
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 6 = ["מאי", "תלמודא", "אימא", "להוציא", "מנחת", "כהנים"]) ∧
    (((context75ap17.drop 10).take 10 = ["יכול", "שאני", "מרבה", "אף", "מנחת", "מאפה", "תלמוד", "לומר", "עליה", "שמן"] ∧ (context75bp1.drop 2).take 10 = ["איזהו", "דבר", "שצריך", "שני", "מיעוטין", "הוי", "אומר", "זו", "מנחת", "מאפה:"]) ∧ ((stillIncluded n 1 > 0 ∧ stillIncluded n 2 = 0) ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold stillIncluded
  omega

end Talmud.LoavesWafersAndTheSecondRestriction
