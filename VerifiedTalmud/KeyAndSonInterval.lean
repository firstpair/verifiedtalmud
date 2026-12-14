import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 46a:8. Rav Ashi compares already held money to borrowing until a son arrives or a key is found.
MODEL: Assume the full amount is held and either event gives access. Compare ends of the temporary access gap, using whole ticks and excluding the event instant.
-/
namespace Talmud.KeyAndSonInterval
open Catalog

def test (v : Person) (s k t : Nat) := v=«rav-ashi» ∧ (t<s ∧ t<k)

theorem criterion (s k t : Nat) :
    test «rav-ashi» s k t ↔ t<min s k := by
  simp [test] at * <;> grind

theorem boundary (s k t d : Nat) (_h : test «rav-ashi» s k t) :
    ¬test «rav-ashi» s k (t+d) ↔ min s k-t≤d := by
  simp [test] at * <;> grind

end Talmud.KeyAndSonInterval
