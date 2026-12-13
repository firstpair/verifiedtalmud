import VerifiedTalmud.Catalog

namespace Talmud.ControlledCoins
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:8:1–2.
MODELING: Follow Rabbi’s attribution to Meir. Fix the restriction on the husband. Model the danger of his acquiring through unrestricted acquisition by the daughter, leaving other modes open. -/

def reaches (r p : Person) (offered neither : Prop) := r=rabi ∧ p=«rabbi-meir» ∧ offered ∧ ¬neither

theorem clause (o : Prop) : reaches rabi «rabbi-meir» o False ∧ ¬reaches rabi «rabbi-meir» o True ↔ o := by
  unfold reaches at *
  grind

theorem both (a b : Prop) : ¬(reaches rabi «rabbi-meir» True a ∨ reaches rabi «rabbi-meir» True b) ↔ a ∧ b := by
  unfold reaches at *
  grind

end Talmud.ControlledCoins
