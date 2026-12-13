import VerifiedTalmud.Catalog

namespace Talmud.OcularDefect
open Catalog
set_option autoImplicit false

def stays (p : Person) (c m : Nat) (o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c<m ∧ o)

theorem ocular (c m : Nat) : (stays «rabbi-yochanan-b-napacha» c m True ∧ ¬stays «rabbi-yochanan-b-napacha» c m False) ↔ c<m := by
  unfold stays at *
  grind

theorem timing (c m k : Nat) (x : stays «rabbi-yochanan-b-napacha» c m True) : ¬stays «rabbi-yochanan-b-napacha» (c+k) m True ↔ m-c≤k := by
  unfold stays at *
  grind

end Talmud.OcularDefect
