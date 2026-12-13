import VerifiedTalmud.Catalog
/-! 24a:6. DISPUTE Record the distinct days of testimony and total incidents for establishing habitual behavior. -/
namespace Talmud.DaysOrIncidents
open Catalog

def established (p : Person) (days incidents : Nat) :=
  if p = «rabbi-yose-b-chalafta» then 3 ≤ days else 3 ≤ incidents

theorem forward (d i : Nat) (h : d ≤ i) (k : established «rabbi-yose-b-chalafta» d i) : established «shimon-bar-yochai» d i := by
  have e : «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [established,e] at *; omega

theorem gap (d i : Nat) :
    (established «shimon-bar-yochai» d i ∧ ¬established «rabbi-yose-b-chalafta» d i) ↔ d < 3 ∧ i ≥ 3 := by
  have e : «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [established,e]; omega

end Talmud.DaysOrIncidents
