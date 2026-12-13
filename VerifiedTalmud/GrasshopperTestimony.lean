import VerifiedTalmud.Catalog

namespace Talmud.GrasshopperTestimony
open Catalog

/- SOURCE: Sotah 35a:9–10.
MODELING: Mesharshiyya questions the warrant for reporting others’ perceptions. Allow direct overhearing or independent evidence. Self-perception alone is not the contested warrant. -/

def objection (p : Person) (selfView : Prop) (heard : Prop) (independent : Prop) := p=«rav-mesharshiya» ∧ selfView ∧ ¬(heard ∨ independent)

theorem disputedStep (selfView : Prop) (heard : Prop) (independent : Prop) : selfView → ¬independent → (objection «rav-mesharshiya» selfView heard independent ↔ ¬heard) := by
  unfold objection at *
  grind

theorem independentReply (selfView : Prop) (heard : Prop) (independent : Prop) : heard → ¬objection «rav-mesharshiya» selfView heard independent ∧ ¬objection «rav-mesharshiya» (¬selfView) heard independent := by
  unfold objection at *
  grind

end Talmud.GrasshopperTestimony
