import VerifiedTalmud.Catalog

namespace Talmud.DewGuarantee
open Catalog
set_option autoImplicit false

def weather (p : Person) (s i r d : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ ((s ∧ ¬i → ¬r) ∧ (s ∧ i → r) ∧ d)

theorem contrast (s i r d : Prop) (x : weather «rabbi-shmuel-b-nahmani» s i r d) (a : s) : (i ↔ r) ∧ (¬i → d ∧ ¬r) := by
  unfold weather at *
  grind

theorem intervention (i r d u v : Prop) (x : weather «rabbi-shmuel-b-nahmani» True i r d) (y : weather «rabbi-shmuel-b-nahmani» True (¬i) u v) : (d ↔ v) ∧ (r ↔ ¬u) := by
  unfold weather at *
  grind

end Talmud.DewGuarantee
