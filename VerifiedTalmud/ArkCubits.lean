import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 4b:14-17. Judah distinguishes building cubits and vessel cubits. Meir uses six handbreadths throughout.
MODEL: Use half-handbreadths and the English expansion of the ark’s height to one and a half vessel cubits. Cover thickness varies for sensitivity analysis.
-/
namespace Talmud.ArkCubits
open Catalog

def height (v : Person) (cover : Nat) :=
  3*(if v=«rabbi-yehudah-b-ilai» then 5 else 6)+cover

theorem band (c : Nat) :
    20≤height «rabbi-meir» c ∧ height «rabbi-yehudah-b-ilai» c<20 ↔ 2≤c ∧ c<5 := by
  simp [height,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega

theorem exactness (c : Nat) :
    height «rabbi-meir» c=20 ↔ height «rabbi-yehudah-b-ilai» c+3=20 ∧ c=2 := by
  simp [height,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega

end Talmud.ArkCubits
