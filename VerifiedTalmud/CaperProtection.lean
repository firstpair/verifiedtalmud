import VerifiedTalmud.Catalog

namespace Talmud.CaperProtection
open Catalog
set_option autoImplicit false

def guards (p : Person) (aliveBefore aliveAfter : Prop) :=
  p=«rava» ∧ aliveBefore ∧ ¬aliveAfter

theorem contrast (a b c : Prop) : (guards «rava» a b ∧ ¬guards «rava» a c) ↔ a ∧ ¬b ∧ c := by
  unfold guards at *
  grind

theorem baseline (a b c : Prop) (h : guards «rava» a b) :
    (¬guards «rava» c b ↔ ¬c) := by
  unfold guards at *
  grind

end Talmud.CaperProtection
