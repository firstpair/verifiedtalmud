import VerifiedTalmud.Catalog
/-! 49b:9. Compare the presence and absence of a qualifying removal. The difference disappears if shaving for another purpose already revoked the status. Hold other acts fixed. Shaving to benefit the tree preserves its status unless another qualifying act intervenes. -/
namespace Talmud.AWholeTreeAndOneLeaf
open Catalog

def words : List String := ["מתני׳", "כיצד", "מבטלה", "קירסם", "וזירד", "נטל", "ממנה", "מקל", "או", "שרביט", "אפי'", "עלה", "ה\"ז", "בטלה", "שיפה", "לצרכה", "אסורה", "שלא", "לצרכה", "מותרת:"]

abbrev revoked2033 (personalRemoval shaved improveTree : Bool) := personalRemoval || (shaved && !improveTree)

theorem textualCase (s i : Bool) :
    ((words.drop 5).take 9 = ["נטל", "ממנה", "מקל", "או", "שרביט", "אפי'", "עלה", "ה\"ז", "בטלה"]) ∧
    (revoked2033 true s i ≠ revoked2033 false s i ↔ s = false ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (r s : Bool) :
    ((words.drop 14).take 6 = ["שיפה", "לצרכה", "אסורה", "שלא", "לצרכה", "מותרת:"]) ∧
    (revoked2033 r s true ≠ revoked2033 r s false ↔ r = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.AWholeTreeAndOneLeaf
