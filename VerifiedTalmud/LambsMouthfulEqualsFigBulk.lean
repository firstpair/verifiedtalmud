import VerifiedTalmud.Catalog
/-! 76a:6. The mishna gives a lamb’s mouthful and the baraita a dried fig bulk. At a threshold expressed in any common integral unit, equality suffices. The answer identifies the two measures. Taking that equality as a premise gives the same threshold test for every quantity. -/
namespace Talmud.LambsMouthfulEqualsFigBulk
open Catalog

def words : List String := ["עמיר", "כמלא", "פי", "טלה:", "והתניא", "כגרוגרת", "אידי", "ואידי", "חד", "שיעורא", "הוא:"]

abbrev reaches (amount measure : Nat) := decide (measure ≤ amount)

theorem textualCase (m : Nat) :
    ((words.drop 0).take 4 = ["עמיר", "כמלא", "פי", "טלה:"] ∧
     (words.drop 4).take 2 = ["והתניא", "כגרוגרת"]) ∧
    (reaches m m = true) := by
  refine ⟨by decide, ?_⟩
  simp [reaches]

theorem consequence (a mouth fig : Nat) :
    ((words.drop 6).take 5 = ["אידי", "ואידי", "חד", "שיעורא", "הוא:"]) ∧
    (mouth = fig → reaches a mouth = reaches a fig) := by
  refine ⟨by decide, ?_⟩
  intro h; rw [h]

end Talmud.LambsMouthfulEqualsFigBulk
