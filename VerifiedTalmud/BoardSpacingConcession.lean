import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 14b:10. Rabbi Meir allows adequate valid material between boards in the disputed narrow-board case where Rabbi Yehuda permits.
MODEL: Follow this baraita’s wording below four, abstracting from narrower categories discussed elsewhere. Assume equal boards of positive width and compare the expressly supported routes using gap at least one board wide.
-/
namespace Talmud.BoardSpacingConcession
open Catalog

def test (v : Person) (w g : Nat) := 0<w ∧ w<4 ∧ (v=«rabbi-meir» ∧ w≤g ∨ v=«rabbi-yehudah-b-ilai»)

theorem criterion (w g : Nat) :
    test «rabbi-yehudah-b-ilai» w g ∧ ¬test «rabbi-meir» w g ↔ 0<w ∧ w<4 ∧ g<w := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (w g k : Nat) (h : test «rabbi-yehudah-b-ilai» w g) :
    test «rabbi-meir» w (g+k) ↔ w-g≤k := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.BoardSpacingConcession
