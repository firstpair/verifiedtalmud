import VerifiedTalmud.Catalog

namespace Talmud.UnstatedDisagreement
open Catalog

/- SOURCE: Bava Kamma 29b:22.
MODELING: The question challenges inferring Elazar's exemption from Yohanan's liability. Test the extra premise that their verdicts must differ. -/

def liability (p : Person) (john : Prop) := p=«rabbi-yochanan-b-napacha» ∧ john

def opposition (john : Prop) (other : Prop) := ¬(john ↔ other)

theorem hiddenPremise (john : Prop) (other : Prop) : liability «rabbi-yochanan-b-napacha» john → (¬other ↔ opposition john other) := by
  unfold liability opposition at *
  grind

theorem compatibility (john : Prop) (other : Prop) : liability «rabbi-yochanan-b-napacha» john → (john ∨ other) ∧ (¬opposition john other ↔ other) := by
  unfold liability opposition at *
  grind

end Talmud.UnstatedDisagreement
