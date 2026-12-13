import VerifiedTalmud.Catalog

namespace Talmud.PreparedDoubt
open Catalog
set_option autoImplicit false

/- Counts for a fixed collection, classified as certain yes, doubt, certain no. -/
def totals (p : Person) (n strict liberal : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ ∃ yes doubt no : Nat,
    n = yes+doubt+no ∧ strict = yes ∧ liberal = yes+doubt

theorem feasible (n a b : Nat) :
    totals «rabbi-yochanan-b-napacha» n a b ↔ a ≤ b ∧ b ≤ n := by
  constructor
  · rintro ⟨_, y,d,m, hn,ha,hb⟩
    omega
  · intro h
    exact ⟨rfl,a,b-a,n-b,by omega,rfl,by omega⟩

theorem recover (n a b y d m : Nat)
    (h : n = y+d+m) (ha : a = y) (hb : b = y+d) :
    d = b-a ∧ m = n-b ∧ (a=b ↔ d=0) := by omega

end Talmud.PreparedDoubt
