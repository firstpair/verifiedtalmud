import VerifiedTalmud.Catalog

namespace Talmud.PriceBeforeMeasure
open Catalog
set_option autoImplicit false

def route (p : Person) (f m r : Prop) := p=«rav-ashi» ∧ ((r ↔ f ∧ m))

theorem contrast (f m a r b : Prop) (x : route «rav-ashi» f m a) (y : route «rav-ashi» f r b) : (¬(a ↔ b) ↔ f ∧ ¬(m ↔ r)) := by
  unfold route at *
  grind

theorem advance (f : Prop) : (route «rav-ashi» f True True ↔ f) ∧ route «rav-ashi» False True False := by
  unfold route at *
  grind

end Talmud.PriceBeforeMeasure
