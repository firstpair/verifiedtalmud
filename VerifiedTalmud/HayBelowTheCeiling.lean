import VerifiedTalmud.Catalog
/-! 79a:16. Use whole handbreadths. Assume an initially sufficient partition and keep all other courtyard conditions fixed. Test the initial inference before the low-ceiling reply in 79a:17. Assume no extension of the partition across a gap. -/
namespace Talmud.HayBelowTheCeiling
open Catalog

def words : List String := ["נתמעט", "התבן", "מעשרה", "טפחים", "שניהן", "אסורין:", "הא", "עשרה", "שרי", "ואע\"ג", "דמידליא", "תקרה", "טובא", "שמע", "מינה", "מחיצות", "שאין", "מגיעות", "לתקרה", "שמן", "מחיצות"]

abbrev partition2137 (hay : Nat) := 10 ≤ hay

theorem textualCase (h d : Nat) :
    ((words.drop 0).take 6 = ["נתמעט", "התבן", "מעשרה", "טפחים", "שניהן", "אסורין:"]) ∧
    (partition2137 h → (partition2137 (h - d) ↔ d ≤ h - 10)) := by
  refine ⟨by decide, ?_⟩
  unfold partition2137
  omega

theorem consequence (h c : Nat) :
    ((words.drop 6).take 7 = ["הא", "עשרה", "שרי", "ואע\"ג", "דמידליא", "תקרה", "טובא"] ∧
     (words.drop 13).take 8 = ["שמע", "מינה", "מחיצות", "שאין", "מגיעות", "לתקרה", "שמן", "מחיצות"]) ∧
    ((partition2137 h ∧ ¬ (c ≤ h)) ↔ 10 ≤ h ∧ h < c) := by
  refine ⟨by decide, ?_⟩
  unfold partition2137
  omega

end Talmud.HayBelowTheCeiling
