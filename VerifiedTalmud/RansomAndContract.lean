import VerifiedTalmud.Catalog
/-! 52a:2–4. DISPUTE Compare the two obligations after a vow followed by captivity, the order favored by Sumkhos. -/
namespace Talmud.RansomAndContract
open Catalog

inductive Duty where | redeem | contract deriving DecidableEq
def owes (p : Person) (d : Duty) := d = .contract ∨ p = «rabbi-eliezer-b-hyrcanus»

theorem common (d : Duty) : (owes «rabbi-eliezer-b-hyrcanus» d ∧ owes «rabbi-yehoshua-b-hananyah» d) ↔ d = .contract := by
  simp [owes,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]

theorem difference (d : Duty) :
    (owes «rabbi-eliezer-b-hyrcanus» d ∧ ¬owes «rabbi-yehoshua-b-hananyah» d) ↔ d = .redeem := by
  cases d <;> simp [owes,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]

end Talmud.RansomAndContract
