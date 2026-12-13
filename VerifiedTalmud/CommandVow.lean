import VerifiedTalmud.Catalog

namespace Talmud.CommandVow
open Catalog
set_option autoImplicit false

def ground (p : Person) (c m : Prop) := p=«rabbi-ila-jerusalem» ∧ c ∧ m

theorem contrast (c m : Prop) : ground «rabbi-ila-jerusalem» c m ∧ ¬ground «rabbi-ila-jerusalem» False m ↔ c ∧ m := by
  unfold ground at *
  grind

theorem necessity (c m : Prop) (a : m) : ¬ground «rabbi-ila-jerusalem» c m ↔ ¬c := by
  unfold ground at *
  grind

end Talmud.CommandVow
