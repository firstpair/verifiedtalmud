import VerifiedTalmud.Catalog

namespace Talmud.RecitationSilence
open Catalog
set_option autoImplicit false

def possible (p : Person) (o m c v : Prop) := p=«rav-ashi» ∧ ((v → m) ∧ (o → m ∧ c))

theorem omission (o m c v : Prop) (x : possible «rav-ashi» o m c v) (a : ¬c) : ¬o ∧ (v → m) := by
  unfold possible at *
  grind

theorem indeterminate : possible «rav-ashi» False True False True ∧ possible «rav-ashi» False True False False := by
  unfold possible at *
  grind

end Talmud.RecitationSilence
