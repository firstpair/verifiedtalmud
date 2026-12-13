import VerifiedTalmud.Catalog
/-! 11b:2. Isolate the stage distinction in Yose ben Kippar’s report. -/
namespace Talmud.SecondUnion
open Catalog

inductive Stage where | betrothal | marriage deriving DecidableEq
def bars (p : Person) (s : Stage) := p = «rabbi-yose-b-kippar» ∧ s = .marriage
theorem changed (a b : Stage) : (¬ bars «rabbi-yose-b-kippar» a ∧ bars «rabbi-yose-b-kippar» b) ↔
    a = .betrothal ∧ b = .marriage := by cases a <;> cases b <;> simp [bars]
theorem recover (a b : Stage) (h : bars «rabbi-yose-b-kippar» a ↔ bars «rabbi-yose-b-kippar» b) : a = b := by
  cases a <;> cases b <;> simp [bars] at *

end Talmud.SecondUnion
