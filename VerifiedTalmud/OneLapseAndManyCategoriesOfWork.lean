import VerifiedTalmud.Catalog
/-! 103b:11. Assume distinct primary labors performed in one period of unawareness. Knowing the day while forgetting the labors counts each category separately. For the converse lapse about the day, all positive category counts yield one offering. The two counts agree only for one category among positive counts. -/
namespace Talmud.OneLapseAndManyCategoriesOfWork
open Catalog

def words : List String := ["אחת", "שמעון", "מאחת", "שם", "משמעון", "הנה", "אבות", "מהנה", "תולדות", "אחת", "שהיא", "הנה", "זדון", "שבת", "ושגגת", "מלאכות", "הנה", "שהיא", "אחת", "שגגת", "שבת", "וזדון", "מלאכות:"]

abbrev count139 (awareOfDay : Bool) (categories : Nat) := if awareOfDay then categories else min categories 1

theorem textualCase (n : Nat) :
    ((words.drop 9).take 7 = ["אחת", "שהיא", "הנה", "זדון", "שבת", "ושגגת", "מלאכות"]) ∧
    (2 ≤ n → 1 < count139 true n ∧ count139 true n = n) := by
  refine ⟨by decide, ?_⟩
  simp [count139]; omega

theorem consequence (n : Nat) :
    ((words.drop 16).take 7 = ["הנה", "שהיא", "אחת", "שגגת", "שבת", "וזדון", "מלאכות:"]) ∧
    (0 < n → count139 false n = 1 ∧ (count139 false n = count139 true n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [count139]; omega

end Talmud.OneLapseAndManyCategoriesOfWork
