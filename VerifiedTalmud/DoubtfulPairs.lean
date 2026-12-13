import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 52a:3-4. Tavyumei’s five-by-five case requires five releases per daughter, replacing one with ḥalitza when one son dies.
MODEL: Scale the number of daughters only. Count acts required, keeping the two forms distinct.
-/
namespace Talmud.DoubtfulPairs
open Catalog

def test (v : Person) (girls bills rites : Nat) := v=«rebbi-tavyome» ∧ ((bills=5*girls ∧ rites=0) ∨ (bills=4*girls ∧ rites=girls))

theorem balance (g b r : Nat) (h : test «rebbi-tavyome» g b r) :
    b+r=5*g ∧ (0<r ↔ b<5*g) := by
  simp [test] at * <;> omega

theorem reconstruct (g b r : Nat) (h : test «rebbi-tavyome» g b r) (k : b=20) :
    (g=5 ∧ r=5) ∨ (g=4 ∧ r=0) := by
  simp [test] at * <;> omega

end Talmud.DoubtfulPairs
