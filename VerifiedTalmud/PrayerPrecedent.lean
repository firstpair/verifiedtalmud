import VerifiedTalmud.Catalog

namespace Talmud.PrayerPrecedent
open Catalog
set_option autoImplicit false

def precedent (p : Person) (g e : Prop) := (p=«rabbi-yehoshua-b-hananyah» ∧ e) ∨ (p=«rabbi-eliezer-b-hyrcanus» ∧ (g → ¬e))

theorem split (g e : Prop) (h : g) : precedent «rabbi-yehoshua-b-hananyah» g e ↔ ¬precedent «rabbi-eliezer-b-hyrcanus» g e := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold precedent at *
  grind

theorem exception (g e : Prop) (a : precedent «rabbi-yehoshua-b-hananyah» g e) (b : precedent «rabbi-eliezer-b-hyrcanus» g e) : ¬g := by
  have distinct : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold precedent at *
  grind

end Talmud.PrayerPrecedent
