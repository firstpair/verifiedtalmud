import VerifiedTalmud.Catalog

namespace Talmud.YouthAndFirstMarriage
open Catalog

/- SOURCE: Sanhedrin 22a:22.
MODELING: Compare Shmuel bar Nahman's exception with Yehuda's reported necessary condition for comfort. Test separately the premise that the first wife was the wife of youth. -/

def irreplaceable (p : Person) (youth : Prop) (replaceable : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (youth → ¬replaceable)

def necessary (p : Person) (first : Prop) (comfort : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (comfort → first)

theorem withIdentification (youth : Prop) (first : Prop) (replaceable : Prop) (comfort : Prop) : irreplaceable «rabbi-shmuel-b-nahmani» youth replaceable → necessary «rav-yehudah-b-yechezkel» first comfort → (first → youth) → comfort → ¬replaceable := by
  unfold irreplaceable necessary at *
  grind

theorem withoutIdentification (youth : Prop) (first : Prop) (replaceable : Prop) (comfort : Prop) : irreplaceable «rabbi-shmuel-b-nahmani» youth replaceable → necessary «rav-yehudah-b-yechezkel» first comfort → comfort → replaceable → first ∧ ¬youth := by
  unfold irreplaceable necessary at *
  grind

end Talmud.YouthAndFirstMarriage
