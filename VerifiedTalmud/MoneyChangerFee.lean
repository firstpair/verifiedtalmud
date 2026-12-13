import VerifiedTalmud.Catalog

namespace Talmud.MoneyChangerFee
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 7:3:4.
MODELING: Model the first account of the rejected coin and the response reported by Jacob bar Aha treating physical acceptance as fee status. Compare the fee premise only, leaving the alternative account aside. -/

def strict (paid : Prop) (bad : Prop) (liable : Prop) := bad ∧ paid → liable

def equivalent (p : Person) (held : Prop) (paid : Prop) (bad : Prop) (liable : Prop) := p=«rabbi-yaakov-b-acha» ∧ (bad ∧ (held ∨ paid) → liable)

theorem disputedApplication (held : Prop) (paid : Prop) (bad : Prop) (liable : Prop) : strict paid bad liable ∧ ¬equivalent «rabbi-yaakov-b-acha» held paid bad liable ↔ bad ∧ held ∧ ¬paid ∧ ¬liable := by
  unfold strict equivalent at *
  grind

theorem noConverseCharge (held : Prop) (paid : Prop) (bad : Prop) (liable : Prop) : bad → equivalent «rabbi-yaakov-b-acha» held paid bad liable → (¬liable → ¬held ∧ ¬paid) ∧ equivalent «rabbi-yaakov-b-acha» False False bad True := by
  unfold equivalent at *
  grind

end Talmud.MoneyChangerFee
