import VerifiedTalmud.Catalog

namespace Talmud.ReturnExtent
open Catalog
set_option autoImplicit false

def returnScope (p : Person) (e r a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r ↔ e) ∧ a)

theorem separate (e r a : Prop) (x : returnScope «rabbi-yochanan-b-napacha» e r a) : (¬(r ↔ a) ↔ ¬e) ∧ (r → a) := by
  unfold returnScope at *
  grind

theorem change (e r a : Prop) (x : returnScope «rabbi-yochanan-b-napacha» e r a) : returnScope «rabbi-yochanan-b-napacha» (¬e) (¬r) a ∧ ¬returnScope «rabbi-yochanan-b-napacha» (¬e) r a := by
  unfold returnScope at *
  grind

end Talmud.ReturnExtent
