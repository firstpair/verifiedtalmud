import VerifiedTalmud.Catalog

namespace Talmud.InterveningObservation
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 2:6:2.
MODELING: Compare the two reports about a missed observation between positive endpoints. Preserve the final uncertainty attributed by Huna and the competing definite answer. No ruling on the analogous animal case is presumed. -/

def huna (p : Person) (first : Prop) (missed : Prop) (last : Prop) (definite : Prop) := p=«rav-huna» ∧ (first ∧ missed ∧ last → ¬definite)

def alternative (first : Prop) (missed : Prop) (last : Prop) (definite : Prop) := first ∧ missed ∧ last → definite

theorem preciselyWhenReportsConflict (first : Prop) (missed : Prop) (last : Prop) (definite : Prop) : ¬(huna «rav-huna» first missed last definite ∧ alternative first missed last definite) ↔ first ∧ missed ∧ last := by
  unfold huna alternative at *
  grind

theorem divergentHearings (first : Prop) (missed : Prop) (last : Prop) : first → missed → last → huna «rav-huna» first missed last False ∧ alternative first missed last True ∧ ¬alternative first missed last False := by
  unfold huna alternative at *
  grind

end Talmud.InterveningObservation
