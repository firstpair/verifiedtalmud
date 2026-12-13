import VerifiedTalmud.Catalog

namespace Talmud.ExchangeLamb
open Catalog
set_option autoImplicit false

def enough (p : Person) (ordinary exceptional need : Nat) :=
  need ≤ ordinary + (if p=«rav-ashi» then exceptional else 0)

theorem gap (o e n : Nat) : (enough «rav-ashi» o e n ∧ ¬enough «mar-zutra» o e n) ↔ o<n ∧ n≤o+e := by
  have h : «mar-zutra» ≠ «rav-ashi» := by decide
  simp [enough,h,and_comm]

theorem minimum (o e n : Nat) (x : ¬enough «mar-zutra» o e n) :
    enough «rav-ashi» o e n ↔ 0<n-o ∧ n-o≤e := by
  have h : «mar-zutra» ≠ «rav-ashi» := by decide
  simp [enough,h] at *
  omega

end Talmud.ExchangeLamb
