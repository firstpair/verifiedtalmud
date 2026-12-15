import VerifiedTalmud.Catalog
/-! 100a:14. Use whole month labels measured to the same birth under the two proposed reckonings. This is a calculation on the text, without a biological inference. The two counts coincide only inside the interval excluded by a full three-month wait. -/
namespace Talmud.TwoGestationalCountsAndUncertainPaternity
open Catalog

def words : List String := ["מתני׳", "מי", "שלא", "שהתה", "אחר", "בעלה", "שלשה", "חדשים", "ונשאת", "וילדה", "ואין", "ידוע", "אם", "בן", "תשעה", "לראשון", "אם", "בן", "שבעה", "לאחרון", "היו", "לה", "בנים", "מן", "הראשון", "ובנים", "מן", "השני", "חולצין", "ולא", "מייבמין", "וכן", "הוא", "להם", "חולץ", "ולא", "מייבם"]

abbrev aligns68 (gap : Nat) := 9 = gap + 7

theorem textualCase (gap : Nat) :
    ((words.drop 1).take 9 = ["מי", "שלא", "שהתה", "אחר", "בעלה", "שלשה", "חדשים", "ונשאת", "וילדה"] ∧
     (words.drop 12).take 8 = ["אם", "בן", "תשעה", "לראשון", "אם", "בן", "שבעה", "לאחרון"]) ∧
    (aligns68 gap ↔ gap = 2) := by
  refine ⟨by decide, ?_⟩
  unfold aligns68
  omega

theorem consequence (gap : Nat) :
    ((words.drop 6).take 2 = ["שלשה", "חדשים"] ∧
     (words.drop 12).take 8 = ["אם", "בן", "תשעה", "לראשון", "אם", "בן", "שבעה", "לאחרון"]) ∧
    (3 ≤ gap → ¬ aligns68 gap) := by
  refine ⟨by decide, ?_⟩
  unfold aligns68
  omega

end Talmud.TwoGestationalCountsAndUncertainPaternity
