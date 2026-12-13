import VerifiedTalmud.Catalog

namespace Talmud.PrayerGarment
open Catalog
set_option autoImplicit false

def route (p : Person) (f g c : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((f ∧ c) ∨ (¬f ∧ g))

theorem change (g c : Prop) : (route «rav-yehudah-b-yechezkel» False g c ∧ ¬route «rav-yehudah-b-yechezkel» True g c) ↔ g ∧ ¬c := by
  unfold route at *
  grind

theorem sensitivity (f g c : Prop) (x : f) (h : route «rav-yehudah-b-yechezkel» f g c) : c ∧ ¬route «rav-yehudah-b-yechezkel» f g False := by
  unfold route at *
  grind

end Talmud.PrayerGarment
