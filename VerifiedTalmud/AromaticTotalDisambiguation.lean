import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 5a:23-25. The total weight distinguishes a single calamus amount from the proposed doubled reading.
MODEL: Hold the other three amounts fixed at five hundred shekels each.
-/
namespace Talmud.AromaticTotalDisambiguation
open Catalog

def test (c t : Nat) := 500+500+500+c=t

theorem criterion (c : Nat) :
    test c 1750 ↔ c=250 ∧ test (2*c) 2000 := by
  simp [test] at * <;> grind

theorem boundary (c x t : Nat) (q : test c t) :
    test (c+x) 2000 ↔ t≤2000 ∧ x=2000-t := by
  simp [test] at * <;> grind

end Talmud.AromaticTotalDisambiguation
