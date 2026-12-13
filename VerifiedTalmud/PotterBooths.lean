import VerifiedTalmud.Catalog
/-! 8b:2–3. Limit the domain to the two potter’s booths in Levi’s report. The objection would impose an additional gatehouse obligation on the outer booth. Track permanence as the missing premise. -/
namespace Talmud.PotterBooths
open Catalog

inductive Site where | inner | outer deriving DecidableEq
open Site
def holiday (reporter authority : Person) (s : Site) := reporter = «levi-b-sisi» ∧ authority = «rabbi-meir» ∧ s = outer
def door (s : Site) (fixedGate : Prop) := s = inner ∨ s = outer ∧ fixedGate

theorem original (s : Site) :
    holiday «levi-b-sisi» «rabbi-meir» s ↔ ¬ door s False := by
  cases s <;> simp [holiday, door]

theorem objection (k : Prop) :
    (∃ s, holiday «levi-b-sisi» «rabbi-meir» s ∧ door s k) ↔ k := by
  simp [holiday,door]

theorem necessary (k : Prop) :
    (∀ s, holiday «levi-b-sisi» «rabbi-meir» s → ¬ door s k) ↔ ¬ k := by
  simp [holiday,door]

end Talmud.PotterBooths
