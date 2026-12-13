import VerifiedTalmud.Catalog

namespace Talmud.ArkMeasures
open Catalog
set_option autoImplicit false

/-! Sotah 8:3:8–9,12. All dimensions below in finger units,
four per handbreadth. Cubit input c in handbreadths.
Four tablet widths total 48 fingers. Their length is 24.
The two half-handbreadth clearances total 4. No conjecture
about the ambiguous lengthwise fitting in §8. -/
inductive View where | average | vessel

def attribution : View → Person × Person
  | .average => («rabbi-yochanan-b-napacha»,«rabbi-meir»)
  | .vessel => («rabbi-shimon-b-lakish»,«rabbi-yehudah-b-ilai»)

def cubit : View → Nat
  | .average => 6
  | .vessel => 5

def fits (c lengthWalls widthWalls scroll : Nat) :=
  48 + lengthWalls ≤ 10 * c ∧ 24 + 4 + widthWalls + scroll ≤ 6 * c

theorem first_complete (c : Nat) :
    fits c 2 2 0 ↔ 5 ≤ c := by
  unfold fits
  omega

theorem standard_scroll (v : View) (a b : Nat) :
    fits (cubit v) a b 8 ↔
      attribution v = («rabbi-yochanan-b-napacha»,«rabbi-meir») ∧ a ≤ 12 ∧ b = 0 := by
  cases v <;> simp [fits,cubit,attribution,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  all_goals omega

theorem exact_reserve (v : View)
    (h : attribution v = («rabbi-shimon-b-lakish»,«rabbi-yehudah-b-ilai»))
    (a b w : Nat) (ends : 2 ≤ a) (sides : 2 ≤ b) :
    fits (cubit v) a b w ↔ a = 2 ∧ b = 2 ∧ w = 0 := by
  cases v <;>
    simp [attribution,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,cubit,fits] at *
  omega

theorem tight_layout (count c : Nat)
    (lengthEq : 12 * count + 2 = 10*c)
    (widthEq : 24 + 4 + 2 = 6*c) :
    count = 4 ∧ c = 5 := by
  omega

theorem room_comparison (a b w : Nat) (h : fits 5 a b w) :
    fits 6 (a+10) (b+6) w ∧ ¬ fits 5 a b 8 := by
  unfold fits at *
  omega

theorem inside_forces (v : View) (w : Nat) (positive : 0 < w) :
    fits (cubit v) 2 2 w ↔
      attribution v = («rabbi-yochanan-b-napacha»,«rabbi-meir») ∧ w ≤ 6 := by
  cases v <;> simp [fits,cubit,attribution,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]
  all_goals omega

end Talmud.ArkMeasures
