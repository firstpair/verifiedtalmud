import VerifiedTalmud.Catalog
/-! 27b:10. Fixed durations for writing and reading. Compare the three time limits without assuming either activity takes longer. -/
namespace Talmud.DeedReturnClocks
open Catalog

def timely (p : Person) (w r elapsed : Nat) :=
  (p = «rabi» ∧ elapsed < w) ∨ (p = «rabbi-yitzhak» ∧ elapsed < r)


theorem disagree (w r t : Nat) :
    (¬(timely «rabi» w r t ↔ timely «rabbi-yitzhak» w r t)) ↔ min w r ≤ t ∧ t < max w r := by simp [timely, «rabi», «rabbi-yitzhak»]; omega

theorem others (w r t : Nat) (h : timely «rabi» w r t ∨ timely «rabbi-yitzhak» w r t) :
    t < w + r := by unfold timely at h; omega

end Talmud.DeedReturnClocks
