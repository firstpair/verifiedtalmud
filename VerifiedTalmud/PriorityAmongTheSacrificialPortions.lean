import VerifiedTalmud.Catalog
/-! 27a:18. Both head and fat have priority. The later of their two positions must still precede every other piece under comparison. Interchanging their positions preserves the comparison with the remaining pieces. -/
namespace Talmud.PriorityAmongTheSacrificialPortions
open Catalog

def words : List String := ["וראשו", "ופדרו", "למה", "לי", "מיבעי", "ליה", "לכדתניא", "מנין", "לראש", "ופדר", "שקודמין", "לכל", "הנתחים", "ת\"ל", "את", "ראשו", "ואת", "פדרו", "וערך"]

abbrev precede290 (head fat other : Nat) := head < other ∧ fat < other

theorem textualCase (h f o : Nat) :
    ((words.drop 7).take 6 = ["מנין", "לראש", "ופדר", "שקודמין", "לכל", "הנתחים"]) ∧
    (precede290 h f o ↔ max h f < o) := by
  refine ⟨by decide, ?_⟩
  unfold precede290
  omega

theorem consequence (h f o : Nat) :
    ((words.drop 14).take 5 = ["את", "ראשו", "ואת", "פדרו", "וערך"]) ∧
    (precede290 h f o ↔ precede290 f h o) := by
  refine ⟨by decide, ?_⟩
  unfold precede290
  omega

end Talmud.PriorityAmongTheSacrificialPortions
