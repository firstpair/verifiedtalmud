import VerifiedTalmud.Catalog
/-! 27b:18. Number the days of mourning and take the first stage to end with day three. The third stage begins after the seventh day. -/
namespace Talmud.MournerSwordStages
open Catalog

def words : List String := ["אמר", "רבי", "לוי", "אבל", "שלשה", "ימים", "הראשונים", "יראה", "את", "עצמו", "כאילו", "חרב", "מונחת", "לו", "בין", "שתי", "(יריכותיו)", "משלשה", "עד", "שבעה", "כאילו", "מונחת", "לו", "כנגדו", "בקרן", "זוית", "מכאן", "ואילך", "כאילו", "עוברת", "כנגדו", "בשוק:"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 1).take 2 = ["רבי", "לוי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 4).take 3 = ["שלשה", "ימים", "הראשונים"] ∧
     (words.drop 17).take 3 = ["משלשה", "עד", "שבעה"]) ∧
    (d ≤ 7 → (¬ d ≤ 3 ↔ 4 ≤ d ∧ d ≤ 7)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 26).take 6 = ["מכאן", "ואילך", "כאילו", "עוברת", "כנגדו", "בשוק:"]) ∧
    ((d ≤ 3 ∨ (3 < d ∧ d ≤ 7) ∨ 7 < d) ∧ ¬ (d ≤ 3 ∧ 7 < d)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MournerSwordStages
