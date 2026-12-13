import VerifiedTalmud.Catalog

namespace Talmud.SubstitutionPower
open Catalog
set_option autoImplicit false

def ruling (p : Person) (a e u : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ¬u ∧ (a → e)

theorem counter (a e u : Prop) (x : ruling «rav-yehudah-b-yechezkel» a e u) (h : a) : e ∧ ¬(e → u) := by
  unfold ruling at *
  grind

theorem silence (a u : Prop) : ruling «rav-yehudah-b-yechezkel» a False u ∧ ruling «rav-yehudah-b-yechezkel» a True u ↔ ¬a ∧ ¬u := by
  unfold ruling at *
  grind

end Talmud.SubstitutionPower
