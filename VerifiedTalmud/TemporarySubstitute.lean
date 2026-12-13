import VerifiedTalmud.Catalog

namespace Talmud.TemporarySubstitute
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:29–30.
MODELING: Distinguish actual temporary service from later eligibility after the original priest returns. After substitution ends, compare the printed Hebrew פסולה in Rabbi Yohanan's ruling with the bracketed English alternative of validity. Both retain the separate exclusions from office. -/

def status (returned : Prop) (served : Prop) (high : Prop) (ordinary : Prop) := returned ∧ served → ¬high ∧ ¬ordinary

def subsequent (p : Person) (returned : Prop) (served : Prop) (valid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (returned ∧ served → ¬valid)

def alternate (returned : Prop) (served : Prop) (valid : Prop) := returned ∧ served → valid

theorem noResidualOffice (returned : Prop) (served : Prop) (high : Prop) (ordinary : Prop) (valid : Prop) : status returned served high ordinary → subsequent «rabbi-yochanan-b-napacha» returned served valid → returned → served → ¬(high ∨ ordinary ∨ valid) := by
  unfold status subsequent at *
  grind

theorem effectOfTheVariant (returned : Prop) (served : Prop) (high : Prop) (ordinary : Prop) (valid : Prop) : returned → served → status returned served high ordinary → alternate returned served valid → ¬subsequent «rabbi-yochanan-b-napacha» returned served valid ∧ valid ∧ ¬high ∧ ¬ordinary := by
  unfold status subsequent alternate at *
  grind

end Talmud.TemporarySubstitute
