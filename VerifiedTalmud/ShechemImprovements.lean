import VerifiedTalmud.Catalog

namespace Talmud.ShechemImprovements
open Catalog

/- SOURCE: Shabbat 33b:10.
MODELING: Rav, Shmuel and Yohanan identify civic improvements. Treat these as alternative readings of a common act without claiming exclusivity. -/

def first (p : Person) (currency : Prop) := p=rav ∧ currency

def second (p : Person) (markets : Prop) := p=«shmuel-(amora)» ∧ markets

def third (p : Person) (baths : Prop) := p=«rabbi-yochanan-b-napacha» ∧ baths

theorem sharedConclusion (currency : Prop) (markets : Prop) (baths : Prop) : first rav currency ∨ second «shmuel-(amora)» markets ∨ third «rabbi-yochanan-b-napacha» baths → ¬currency → ¬markets → baths := by
  unfold first second third at *
  grind

theorem nonexclusiveWitness  : first rav True ∧ second «shmuel-(amora)» True ∧ ¬third «rabbi-yochanan-b-napacha» False := by
  unfold first second third at *
  grind

end Talmud.ShechemImprovements
