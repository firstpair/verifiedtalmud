import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:3:3. Bon bar Hiyya questions liability on ownerless produce and receives a one-by-one acquisition answer.
MODEL: Compare items still ownerless with individually acquired items within a fixed batch. Test the ownership objection alone, leaving storage as a separate consideration.
-/
namespace Talmud.ReacquiredOnionCase
open Catalog

def test (v : Person) (n r : Nat) := v=«rebbi-abun-b-rebbi-hiyya» ∧ (r≤n ∧ 0<n-r)

theorem criterion (n r : Nat) (q : r≤n) :
    ¬test «rebbi-abun-b-rebbi-hiyya» n r ↔ r=n := by
  simp [test] at * <;> grind

theorem boundary (n r k : Nat) (h : test «rebbi-abun-b-rebbi-hiyya» n r) (q : k≤n-r) :
    test «rebbi-abun-b-rebbi-hiyya» n (r+k) ↔ k<n-r := by
  simp [test] at * <;> grind

end Talmud.ReacquiredOnionCase
