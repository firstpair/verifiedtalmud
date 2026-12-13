import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 2:1:4. Rabbi Yose contrasts eating and drinking with two explicitly separate loaf oaths.
MODEL: Compare grouping a pair as one with counting both, keeping distinct vows separate and leaving personal identity unresolved.
-/
namespace Talmud.FoodOathCounts
open Catalog

def test (s p n : Nat) := n=s+2*p

theorem criterion (s p n : Nat) (h : test s p n) :
    n-(s+p)=p ∧ (n=s+p ↔ p=0) := by
  simp [test] at * <;> grind

theorem boundary (s p n k : Nat) (h : test s p n) (q : k≤p) :
    test (s+k) (p-k) (n-k) := by
  simp [test] at * <;> grind

end Talmud.FoodOathCounts
