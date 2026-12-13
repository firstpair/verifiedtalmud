import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:4:7. Nahum of Gamzo postpones his response to a request until his return and finds the petitioner has died.
MODEL: Take a definite request time a, last available time b and planned return r with the request still actionable when made. Compare opportunities only. The story does not establish that timing caused the death.
-/
namespace Talmud.NahumDeferredGift
open Catalog

def test (v : Person) (a b r : Nat) := v=«nahum-of-gamzo» ∧ (a≤b ∧ b<r)

theorem criterion (a b r : Nat) (_h : test «nahum-of-gamzo» a b r) :
    a<r ∧ r-a=(b-a)+(r-b) := by
  simp [test] at * <;> omega

theorem boundary (a b r k : Nat) (q : test «nahum-of-gamzo» a b r) (_h : k≤r-a) :
    ¬test «nahum-of-gamzo» a b (r-k) ↔ r-b≤k := by
  simp [test] at * <;> omega

end Talmud.NahumDeferredGift
