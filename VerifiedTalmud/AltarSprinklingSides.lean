import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:6:1-2. Rabbi Eliezer’s north-side reading and the shared requirement to sprinkle on the surface.
MODEL: Seven applications, partitioned by side with a count of obstructed applications. Contrast the rabbis’ south reading by interchanging the side counts.
-/
namespace Talmud.AltarSprinklingSides
open Catalog

def test (v : Person) (n s b : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (n+s=7 ∧ n=7 ∧ b=0)

theorem criterion (n s b : Nat) (h : test «rabbi-eliezer-b-hyrcanus» n s b) :
    s=0 ∧ ¬test «rabbi-eliezer-b-hyrcanus» s n b := by
  simp [test] at * <;> grind

theorem boundary (n s b k : Nat) (h : n+s=7) (q : k≤s) :
    test «rabbi-eliezer-b-hyrcanus» (n+k) (s-k) b ↔ k=s ∧ b=0 := by
  simp [test] at * <;> grind

end Talmud.AltarSprinklingSides
