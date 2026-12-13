import VerifiedTalmud.Catalog

namespace Talmud.PresumptionVersions
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:10:2.
MODELING: Keep the two reports distinct. Status means accepting the presumption in the personal status case. Burning concerns impure food. The first report leaves the latter open. -/

def earlier (p : Person) (status : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬status

def later (p : Person) (status : Prop) (burning : Prop) := p=«rabbi-shimon-b-lakish» ∧ status ∧ burning

def counterpart (p : Person) (status : Prop) (burning : Prop) := p=«rabbi-yochanan-b-napacha» ∧ status ∧ ¬burning

theorem conflictingVersions (status : Prop) (burning : Prop) : earlier «rabbi-shimon-b-lakish» status → ¬later «rabbi-shimon-b-lakish» status burning ∧ ¬counterpart «rabbi-yochanan-b-napacha» status burning := by
  unfold earlier later counterpart at *
  grind

theorem preciseDivision (status : Prop) (burning : Prop) : (later «rabbi-shimon-b-lakish» status burning ∨ counterpart «rabbi-yochanan-b-napacha» status burning) ∧ ¬(later «rabbi-shimon-b-lakish» status burning ∧ counterpart «rabbi-yochanan-b-napacha» status burning) ↔ status := by
  unfold later counterpart at *
  grind

end Talmud.PresumptionVersions
