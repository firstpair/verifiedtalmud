import VerifiedTalmud.Catalog
import VerifiedTalmud.OneOfferingTwoBreads
/-! 63a:17. The response to Rabbi Yehuda continues on 63b:1. Distinguish the hypothetical repetition at the start of the question from its report of one occurrence in the verse. Count a form once whenever its quantity is positive. The mismatch with one mention arises precisely when both forms are represented. -/
namespace Talmud.ShimonCountsOneOfferingForTwoForms
open Catalog

def words : List String := ["אמר", "לו", "רבי", "שמעון"]

abbrev verse1401 := Talmud.OneOfferingTwoBreads.words
abbrev separate1401 (loaf wafer : Nat) := (if loaf = 0 then 0 else 1) + (if wafer = 0 then 0 else 1)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["אמר", "לו", "רבי", "שמעון"]) ∧
    ((verse1401.drop 9).take 7 = ["אלא","קרבן","אחד","ונאמר","בו","חלות","ורקיקין"] ∧ separate1401 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 2 = ["רבי", "שמעון"]) ∧
    (1 < separate1401 a b ↔ 0 < a ∧ 0 < b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp [separate1401]

end Talmud.ShimonCountsOneOfferingForTwoForms
