import VerifiedTalmud.Catalog

namespace Talmud.TwinShares
open Catalog
set_option autoImplicit false

def priestValue (p : Person) (low high : Nat) :=
  if p = «rabbi-yose-hagelili» then low+high
  else if p = «rabbi-tarfon» then high else low

theorem difference (a b : Nat) (h : a ≤ b) :
    priestValue «rabbi-tarfon» a b - priestValue «rabbi-akiva» a b = b-a ∧
    (priestValue «rabbi-tarfon» a b = priestValue «rabbi-akiva» a b ↔ a = b) := by
  simp [priestValue,show «rabbi-tarfon» ≠ «rabbi-yose-hagelili» by decide,
    show «rabbi-akiva» ≠ «rabbi-yose-hagelili» by decide,show «rabbi-akiva» ≠ «rabbi-tarfon» by decide]
  omega

theorem combined (a b : Nat) :
    priestValue «rabbi-tarfon» a b + priestValue «rabbi-akiva» a b =
    priestValue «rabbi-yose-hagelili» a b := by
  simp [priestValue,show «rabbi-tarfon» ≠ «rabbi-yose-hagelili» by decide,
    show «rabbi-akiva» ≠ «rabbi-yose-hagelili» by decide,show «rabbi-akiva» ≠ «rabbi-tarfon» by decide]
  omega

end Talmud.TwinShares
