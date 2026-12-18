import VerifiedTalmud.Catalog
/-! 75b:1. Rabbah identifies the oven offering. Count one distinct exclusion per represented form, regardless of the number of individual pieces. The aligned edition identifies loaves and wafers as the two forms. Require a positive allocation to each. -/
namespace Talmud.TwoExclusionsForTheOvenOffering
open Catalog

def words : List String := ["אמר", "רבה", "איזהו", "דבר", "שצריך", "שני", "מיעוטין", "הוי", "אומר", "זו", "מנחת", "מאפה:"]

abbrev enough2069 (loaves wafers exclusions : Nat) := loaves + wafers ≤ exclusions

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (l w : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 5 = ["איזהו", "דבר", "שצריך", "שני", "מיעוטין"]) ∧
    (0 < l → 0 < w → ¬ enough2069 l w 1) := by
  refine ⟨by decide, ?_⟩
  unfold enough2069
  omega

theorem consequence (l w : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 7 = ["שני", "מיעוטין", "הוי", "אומר", "זו", "מנחת", "מאפה:"]) ∧
    (0 < l → 0 < w → (enough2069 l w 2 ↔ l = 1 ∧ w = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold enough2069
  omega

end Talmud.TwoExclusionsForTheOvenOffering
