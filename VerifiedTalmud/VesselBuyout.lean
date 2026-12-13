import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:1:6. One and a half vessels cover the ketubah. Two contrary buyouts are reported in the names of Huna and Nahman bar Jacob without assigning the views.
MODEL: Two equal vessels, each worth twice a positive unit. Price the unmatched half interest at one unit, with no transaction costs.
-/
namespace Talmud.VesselBuyout
open Catalog

def net (v : Person) (hers : Bool) (unit payment : Nat) :=
  if v=«rav-huna» ∧ hers then 4*unit-payment else 2*unit+payment

theorem fair (u p : Nat) :
    net «rav-huna» true u p = net «rav-huna» false u p ↔ p=u := by
  simp [net]; omega

theorem preserved (u : Nat) (h : Bool) :
    net «rav-huna» h u u = 3*u := by
  cases h <;> simp [net] <;> omega

theorem amountNotTitle (u : Nat) (hu : 0<u) :
    net «rav-huna» true u u = net «rav-huna» false u u ∧ 4*u≠2*u := by
  rw [fair]; omega

end Talmud.VesselBuyout
