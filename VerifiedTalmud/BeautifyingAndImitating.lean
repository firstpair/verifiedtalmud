import VerifiedTalmud.Catalog

namespace Talmud.BeautifyingAndImitating
open Catalog
set_option autoImplicit false

def fulfills (p : Person) (m g c : Prop) := (p=«rabbi-yishmael-b-elisha» ∧ m) ∨ (p=«abba-shaul» ∧ g ∧ c)

theorem joint (m g c : Prop) : (fulfills «rabbi-yishmael-b-elisha» m g c ∧ fulfills «abba-shaul» m g c) ↔ m ∧ g ∧ c := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «abba-shaul» := by decide
  unfold fulfills at *
  grind

theorem difference (m g c : Prop) (x : fulfills «rabbi-yishmael-b-elisha» m g c) : ¬fulfills «abba-shaul» m g c ↔ ¬g ∨ ¬c := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «abba-shaul» := by decide
  unfold fulfills at *
  grind

end Talmud.BeautifyingAndImitating
