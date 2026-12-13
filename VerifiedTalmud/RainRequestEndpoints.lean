import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:2:1. Rabbi Yehuda ends requests after Passover and Rabbi Meir after Nisan.
MODEL: Compare requests during the closing season with symbolic ordered endpoints. Keep requests distinct from liturgical mentions.
-/
namespace Talmud.RainRequestEndpoints
open Catalog

def test (v : Person) (p n d : Nat) := v=«rabbi-yehudah-b-ilai» ∧ d≤p ∨ v=«rabbi-meir» ∧ d≤n

theorem criterion (p n d : Nat) :
    test «rabbi-meir» p n d ∧ ¬test «rabbi-yehudah-b-ilai» p n d ↔ p<d ∧ d≤n := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (p n d : Nat) (h : test «rabbi-meir» p n d) (q : ¬test «rabbi-yehudah-b-ilai» p n d) :
    (d-p)+(n-d)=n-p ∧ p<n := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.RainRequestEndpoints
