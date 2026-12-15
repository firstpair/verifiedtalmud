import VerifiedTalmud.Catalog
/-! 76a:1–2. Measure remaining and lost flesh in common units and restrict the comparison to the fracture clause. Hold the lost portion fixed. Equality of the portions fails the stated majority condition. -/
namespace Talmud.TheMajorityRemainingAtTheFracture
open Catalog

def paragraph1 : List String := ["מתני׳", "בהמה", "שנחתכו", "רגליה", "מן", "הארכובה", "ולמטה", "כשרה", "מן", "הארכובה", "ולמעלה", "פסולה", "וכן", "שניטל", "צומת", "הגידין"]
def paragraph2 : List String := ["נשבר", "העצם", "אם", "רוב", "הבשר", "קיים", "שחיטתו", "מטהרתו", "ואם", "לאו", "אין", "שחיטתו", "מטהרתו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev majority (remaining lost : Nat) : Prop := lost < remaining

theorem textualCase (r l : Nat) :
    ((words.drop 16).take 8 = ["נשבר", "העצם", "אם", "רוב", "הבשר", "קיים", "שחיטתו", "מטהרתו"]) ∧
    (majority r l ↔ r + l < 2 * r) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (r l : Nat) :
    ((words.drop 24).take 5 = ["ואם", "לאו", "אין", "שחיטתו", "מטהרתו:"]) ∧
    (majority r l ∧ (r = 0 ∨ ¬ majority (r - 1) l) ↔ r = l + 1) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

end Talmud.TheMajorityRemainingAtTheFracture
