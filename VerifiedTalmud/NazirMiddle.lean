import VerifiedTalmud.Catalog

namespace Talmud.NazirMiddle
open Catalog
set_option autoImplicit false

def strictCount (p : Person) (clear middle : Nat) :=
  if p = «rabbi-yochanan-b-napacha» then clear else clear + middle

theorem disagreement (c m : Nat) :
    strictCount «rabbi-shimon-b-lakish» c m - strictCount «rabbi-yochanan-b-napacha» c m = m := by
  simp [strictCount,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

theorem recategorize (c m k : Nat) (h : k ≤ m) :
    strictCount «rabbi-shimon-b-lakish» (c+k) (m-k) =
      strictCount «rabbi-shimon-b-lakish» c m ∧
    strictCount «rabbi-yochanan-b-napacha» (c+k) (m-k) = strictCount «rabbi-yochanan-b-napacha» c m + k := by
  simp [strictCount,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]
  omega

end Talmud.NazirMiddle
