import VerifiedTalmud.Catalog

namespace Talmud.MomentAndYears
open Catalog
set_option autoImplicit false

def witnesses (p : Person) (s l t : Nat) := p=«rabi» ∧ (s<l ∧ t≤s ∧ t≤l)

theorem bound (s l t : Nat) (x : witnesses «rabi» s l t) : t<l ∧ ¬(l≤t) := by
  unfold witnesses at *
  grind

theorem notUniform (s l : Nat) (a : s<l) : witnesses «rabi» s l s ∧ ¬witnesses «rabi» s l l ∧ ¬(s=l) := by
  unfold witnesses at *
  grind

end Talmud.MomentAndYears
