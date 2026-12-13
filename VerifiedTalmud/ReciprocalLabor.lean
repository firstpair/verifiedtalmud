import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalLabor
open Catalog
set_option autoImplicit false

def exchange (a b : Prop) := ((a ↔ b))

theorem chain (a b c : Prop) (x : exchange a b) (y : exchange b c) : exchange a c ∧ exchange c a := by
  unfold exchange at *
  grind

theorem contrast (a b c : Prop) (x : ¬exchange a b) (y : ¬exchange b c) : exchange a c ∧ ¬(a ↔ b) := by
  unfold exchange at *
  grind

end Talmud.ReciprocalLabor
