import VerifiedTalmud.Catalog
/-! 58b:1. Count completed months from storage at picking. Only the twelve-month condition in the passage is modeled. Assume as in the aligned explanation that an organism present now is less than twelve months old. This reconstructs the argument within that premise. -/
namespace Talmud.TwelveMonthsInTheJar
open Catalog

def words : List String := ["הני", "תמרי", "דכדא", "לבתר", "תריסר", "ירחי", "שתא", "שריין"]

abbrev elapsed (picked nowTime : Nat) := nowTime - picked

theorem textualCase (p n : Nat) :
    ((words.drop 0).take 8 = ["הני", "תמרי", "דכדא", "לבתר", "תריסר", "ירחי", "שתא", "שריין"]) ∧
    (12 ≤ elapsed p n ↔ p + 12 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed; omega

theorem consequence (p n h : Nat) :
    ((words.drop 3).take 4 = ["לבתר", "תריסר", "ירחי", "שתא"]) ∧
    (12 ≤ elapsed p n → elapsed h n < 12 → p < h) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed; omega

end Talmud.TwelveMonthsInTheJar
