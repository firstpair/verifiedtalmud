import VerifiedTalmud.Catalog
import VerifiedTalmud.JubileeOverlap
/-! 9a:1. Judah counts the jubilee in both cycles. Compare repeated boundaries beginning with the first jubilee in year fifty, under fixed periods. Indices start at zero. -/
namespace Talmud.JubileeCoincidence
open Catalog

def jubilee (p : Person) (i : Nat) := 50 + (if p = «rabbi-yehudah-b-ilai» then 49 else 50)*i
def majority (i : Nat) := 50 + 50*i
theorem recurrence (n : Nat) : jubilee «rabbi-yehudah-b-ilai» n = JubileeOverlap.jubileeAt «rabbi-yehudah-b-ilai» 50 n := by
  have := JubileeOverlap.drift 50 n
  simp [jubilee]; omega
theorem meeting (i j : Nat) :
    jubilee «rabbi-yehudah-b-ilai» i = majority j ↔ ∃ k : Nat, i = 50*k ∧ j = 49*k := by
  simp [jubilee,majority]
  constructor
  · intro e; exact ⟨i-j,by omega,by omega⟩
  · rintro ⟨k,rfl,rfl⟩; omega
theorem next (i j : Nat) (pos : 0 < i) (h : jubilee «rabbi-yehudah-b-ilai» i = majority j) :
    2500 ≤ jubilee «rabbi-yehudah-b-ilai» i := by
  rcases (meeting i j).mp h with ⟨k,rfl,rfl⟩; simp [jubilee]; omega
theorem attained : jubilee «rabbi-yehudah-b-ilai» 50 = majority 49 ∧ jubilee «rabbi-yehudah-b-ilai» 50 = 2500 := by decide

end Talmud.JubileeCoincidence
