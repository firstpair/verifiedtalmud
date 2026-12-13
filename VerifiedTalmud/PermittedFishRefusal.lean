import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 24a:18. Rabban Gamliel declines fish that he nevertheless calls permitted.
MODEL: Distinguish permission p from willingness w. Take both as necessary and jointly sufficient for voluntary acceptance in this limited comparison. Do not infer when the fish were caught.
-/
namespace Talmud.PermittedFishRefusal
open Catalog

def test (v : Person) (p w : Prop) := v=«rabban-gamliel» ∧ (p ∧ w)

theorem criterion (p w : Prop) (h : ¬test «rabban-gamliel» p w) :
    (p → ¬w) ∧ (w → ¬p) := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) :
    ¬test «rabban-gamliel» p False ∧ (test «rabban-gamliel» p True ↔ p) := by
  simp [test] at * <;> grind

end Talmud.PermittedFishRefusal
