import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:4:1. The daily offering requires nine through twelve participants.
MODEL: Use the listed counts. The extra pair represents either the afternoon wood bearers or the Sabbath incense bearers, not both together. Water adds one.
-/
namespace Talmud.DailyOfferingHeadcount
open Catalog

def test (p w n : Nat) := p≤1 ∧ w≤1 ∧ n=9+2*p+w

theorem criterion (p w n : Nat) (h : test p w n) :
    9≤n ∧ n≤12 ∧ (11≤n ↔ p=1) := by
  simp [test] at * <;> grind

theorem boundary (p w r t n : Nat) (h : test p w n) (k : test r t n) :
    p=r ∧ w=t := by
  simp [test] at * <;> grind

end Talmud.DailyOfferingHeadcount
