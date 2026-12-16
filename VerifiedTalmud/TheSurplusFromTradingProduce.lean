import VerifiedTalmud.Catalog
/-! 106b:12. Measure both transactions in the same units. A sale above cost yields a positive gain after the purchase amount is recovered. The allocation is the profit. Removing it from the proceeds of the profitable trade leaves the original principal. -/
namespace Talmud.TheSurplusFromTradingProduce
open Catalog

def words : List String := ["פירות", "מאי", "היא", "דתניא", "מותר", "תרומה", "מה", "היו", "עושין", "בה", "לוקחין", "פירות", "בזול", "ומוכרין", "אותם", "ביוקר", "והשכר", "מקיצין", "בו", "את", "המזבח", "וזו", "היא", "ששנינו", "מותר", "פירות", "לקיץ", "המזבח"]

abbrev surplus124 (cost sale : Nat) := sale - cost

theorem textualCase (c s : Nat) :
    ((words.drop 4).take 6 = ["מותר", "תרומה", "מה", "היו", "עושין", "בה"] ∧
     (words.drop 10).take 6 = ["לוקחין", "פירות", "בזול", "ומוכרין", "אותם", "ביוקר"]) ∧
    (c < s → 0 < surplus124 c s ∧ surplus124 c s + c = s) := by
  refine ⟨by decide, ?_⟩
  unfold surplus124
  omega

theorem consequence (c s : Nat) :
    ((words.drop 16).take 5 = ["והשכר", "מקיצין", "בו", "את", "המזבח"] ∧
     (words.drop 24).take 4 = ["מותר", "פירות", "לקיץ", "המזבח"]) ∧
    (c < s → s - surplus124 c s = c) := by
  refine ⟨by decide, ?_⟩
  unfold surplus124
  omega

end Talmud.TheSurplusFromTradingProduce
