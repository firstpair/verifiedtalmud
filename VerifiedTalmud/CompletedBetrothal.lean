import VerifiedTalmud.Catalog

namespace Talmud.CompletedBetrothal
open Catalog
set_option autoImplicit false

def positions (p : Person) (z f s : Prop) := p=«rav-nachman-b-yaakov» ∧ (f ↔ z) ∧ (s ↔ ¬z)

theorem exclusive (z f s : Prop) (h : positions «rav-nachman-b-yaakov» z f s) : (f ↔ ¬s) ∧ (f ∨ s) := by
  unfold positions at *
  grind

theorem reverse (z f s : Prop) (h : positions «rav-nachman-b-yaakov» z f s) : positions «rav-nachman-b-yaakov» (¬z) s f ∧ ¬positions «rav-nachman-b-yaakov» (¬z) f s := by
  unfold positions at *
  grind

end Talmud.CompletedBetrothal
