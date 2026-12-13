import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 2:10:3. Days eighty and ninety lose ten and twenty. A separate issue concerns impurity during the last twenty days, with thirty versus seven days lost.
MODEL: Derive the minimal rollback leaving thirty days of the hundred. Treat later impurity as a separate scenario.
-/
namespace Talmud.SeventiethCutoff
open Catalog

def rollback (d : Nat) := d-70

theorem minimal (d k : Nat) (h : d≤100) :
    30≤100-(d-k) ↔ rollback d ≤ k := by
  unfold rollback; omega

theorem examples :
    rollback 70=0 ∧ rollback 80=10 ∧ rollback 90=20 := by decide

def balance (v : Person) (credit : Nat) :=
  credit - if v=«rabbi-yochanan-b-napacha» ∨ v=«rav» then 30 else 7

theorem lossGap (n : Nat) (h : 30≤n) :
    balance «rebbi-samuel» n = balance «rabbi-yochanan-b-napacha» n + 23 ∧
    balance «rav» n = balance «rabbi-yochanan-b-napacha» n := by
  simp [balance,«rebbi-samuel»,«rabbi-yochanan-b-napacha»,«rav»]; omega

theorem allLost (n : Nat) :
    balance «rabbi-yochanan-b-napacha» n = 0 ↔ n≤30 := by
  simp [balance]; omega

end Talmud.SeventiethCutoff
