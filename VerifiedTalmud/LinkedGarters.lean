import VerifiedTalmud.Catalog

namespace Talmud.LinkedGarters
open Catalog
set_option autoImplicit false

def linked (p : Person) (i c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬i ∧ c

theorem contrast (i c : Prop) : (i ∨ linked «rabbi-yochanan-b-napacha» i c) ↔ i ∨ c := by
  unfold linked at *
  grind

theorem gap (i c : Prop) : ¬i ∧ ¬linked «rabbi-yochanan-b-napacha» i c ↔ ¬i ∧ ¬c := by
  unfold linked at *
  grind

end Talmud.LinkedGarters
