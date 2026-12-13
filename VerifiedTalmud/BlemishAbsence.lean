import VerifiedTalmud.Catalog

namespace Talmud.BlemishAbsence
open Catalog
set_option autoImplicit false

def absence (p : Person) (h t c : Prop) := p=«rabbi-chiyya-b-abba» ∧ ((t ∧ h) ∨ c)

theorem healing (h t c : Prop) (a : absence «rabbi-chiyya-b-abba» h t c) (b : ¬c) : t ∧ h ∧ ¬absence «rabbi-chiyya-b-abba» False t c := by
  unfold absence at *
  grind

theorem permanent (h c : Prop) (x : ¬absence «rabbi-chiyya-b-abba» h False c) (y : absence «rabbi-chiyya-b-abba» h True c) : h ∧ ¬c := by
  unfold absence at *
  grind

end Talmud.BlemishAbsence
