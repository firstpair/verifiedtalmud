import VerifiedTalmud.Catalog

namespace Talmud.CollateralExceptions
open Catalog

/- SOURCE: Arakhin 21a:5–11.
MODELING: Compare the ordinary sin and burnt offerings with Pappa’s two exceptions. The exceptional case is a nazirite for a sin offering and a mother after childbirth for a burnt offering. -/

def pledge (p : Person) (burnt : Prop) (exceptional : Prop) := p=«rav-pappa» ∧ ((burnt ∧ ¬exceptional) ∨ (¬burnt ∧ exceptional))

theorem criterion (burnt : Prop) (exceptional : Prop) : pledge «rav-pappa» (¬burnt) exceptional ↔ ¬pledge «rav-pappa» burnt exceptional := by
  unfold pledge at *
  grind

theorem consequence (burnt : Prop) (exceptional : Prop) : pledge «rav-pappa» (¬burnt) (¬exceptional) ↔ pledge «rav-pappa» burnt exceptional := by
  unfold pledge at *
  grind

end Talmud.CollateralExceptions
