import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 4:1:1–2.
MODEL: Restrict to the described full hand-loads of two or three small
flasks. Partial loads, large jars and carrying conventions are separate.
-/

namespace Talmud.FlaskLoads
open Catalog

def transport (reader : Person) (n trips : Nat) : Prop :=
  reader = «rebbi-hanin-b-levi» ∧ ∃ pairs triples,
    trips = pairs + triples ∧ n = 2*pairs + 3*triples

theorem possible (n t : Nat) :
    transport «rebbi-hanin-b-levi» n t ↔ 2*t ≤ n ∧ n ≤ 3*t := by
  constructor
  · rintro ⟨_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨rfl,3*t-n,n-2*t,by omega,by omega⟩

theorem uniqueLoads (n t a b : Nat)
    (h : transport «rebbi-hanin-b-levi» n t)
    (ht : a+b = t) (hn : 2*a + 3*b = n) : a = 3*t-n ∧ b = n-2*t := by
  have := (possible n t).mp h
  omega

theorem leastTrips (n : Nat) (hn : 2 ≤ n) :
    transport «rebbi-hanin-b-levi» n ((n+2)/3) ∧
    ∀ k, transport «rebbi-hanin-b-levi» n k → (n+2)/3 ≤ k := by
  simp only [possible]
  constructor
  · omega
  · intro k h
    omega

theorem flexible (n : Nat) :
    (∃ t, transport «rebbi-hanin-b-levi» n t ∧ transport «rebbi-hanin-b-levi» n (t+1)) ↔
    n = 6 ∨ 8 ≤ n := by
  simp only [possible]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · intro h
    exact ⟨(n+2)/3,by omega⟩

end Talmud.FlaskLoads
