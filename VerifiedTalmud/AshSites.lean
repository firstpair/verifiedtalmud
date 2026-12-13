import VerifiedTalmud.Catalog
/-! 104b:3–5. DISPUTE Restrict to the bulls and goats designated for burning, separating disqualification on exit from an earlier disqualification after sprinkling. -/
namespace Talmud.AshSites
open Catalog

inductive Stage where | before | after | onExit | proper deriving DecidableEq
inductive Site where | court | mount | outside deriving DecidableEq
def site (p : Person) : Stage → Site
  | .before => .court
  | .after => if p = «levi-b-sisi» then .court else .mount
  | .onExit => .mount
  | .proper => .outside

theorem difference (s : Stage) : site «rav-nachman-b-yaakov» s ≠ site «levi-b-sisi» s ↔ s = .after := by
  cases s <;> decide

theorem recover (a b : Stage) :
    (site «rav-nachman-b-yaakov» a = site «rav-nachman-b-yaakov» b ∧ site «levi-b-sisi» a = site «levi-b-sisi» b) ↔ a = b := by
  cases a <;> cases b <;> decide

theorem individualLoss : site «levi-b-sisi» .before = site «levi-b-sisi» .after ∧
    site «rav-nachman-b-yaakov» .after = site «rav-nachman-b-yaakov» .onExit := by decide

end Talmud.AshSites
