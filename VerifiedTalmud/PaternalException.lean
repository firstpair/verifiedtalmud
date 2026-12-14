import VerifiedTalmud.Catalog

namespace Talmud.PaternalException
open Catalog

/- SOURCE: Yevamot 97a:9.
MODELING: Restrict to the two relatives listed in this clause. Contrast Yehuda's father exception with the opening permission. -/

def opening (allowed : Prop) := allowed

def limited (p : Person) (paternal : Prop) (allowed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (allowed ↔ ¬paternal)

theorem identifyingDisagreement (paternal : Prop) (allowed : Prop) : ¬(opening allowed ↔ limited «rabbi-yehudah-b-ilai» paternal allowed) ↔ paternal := by
  unfold opening limited at *
  grind

theorem acrossRelatives (paternal : Prop) (allowed : Prop) : limited «rabbi-yehudah-b-ilai» paternal allowed → ∀ a : Prop, limited «rabbi-yehudah-b-ilai» (¬paternal) a → ¬(allowed ↔ a) := by
  unfold limited at *
  grind

end Talmud.PaternalException
