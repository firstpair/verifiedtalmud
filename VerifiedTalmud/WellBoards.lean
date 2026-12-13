import VerifiedTalmud.Catalog
/-! Jerusalem Eruvin 2:1:1,10. Count each double corner as one
piece and two visible faces. Use one common effective width per
animal for a scale comparison only. The distances in :10 are approximate. -/
namespace Talmud.WellBoards
open Catalog

def layout (p : Person) (pieces faces : Nat) :=
  (p = «rabbi-meir» ∧ pieces = 8 ∧ faces = 12) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ pieces = 4 ∧ faces = 8)

def builds (p : Person) (double single : Nat) :=
  layout p (double+single) (2*double+single)

theorem recover (d s : Nat) :
    (builds «rabbi-meir» d s ↔ d = 4 ∧ s = 4) ∧
    (builds «rabbi-yehudah-b-ilai» d s ↔ d = 4 ∧ s = 0) := by
  simp [builds,layout,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega

theorem invariant (p : Person) (d s : Nat) (h : builds p d s) : d = 4 := by
  unfold builds layout at h; omega

theorem corrupt : ¬ builds «rabbi-meir» 8 4 ∧ builds «rabbi-meir» 4 4 := by
  rw [(recover _ _).1,(recover _ _).1]; decide

def span (p : Person) (animal width : Nat) :=
  (p = «rabbi-meir» ∧ width = 2*3*animal) ∨
  (p = «rabbi-yehudah-b-ilai» ∧ width = 2*4*animal)

theorem widths (unit a b : Nat) (m : span «rabbi-meir» unit a)
    (y : span «rabbi-yehudah-b-ilai» unit b) :
    4*a = 3*b ∧ b-a = 2*unit := by
  simp [span,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at m y
  omega

theorem scaled (u a b cubit : Nat) (m : span «rabbi-meir» u a)
    (y : span «rabbi-yehudah-b-ilai» u b) (hc : 0 < cubit) (h : a = 10*cubit) :
    13*cubit < b ∧ b < 14*cubit ∧ 3*(b-13*cubit) = cubit := by
  have := widths u a b m y; omega

theorem realizable (c : Nat) :
    (∃ u b, span «rabbi-meir» u (10*c) ∧ span «rabbi-yehudah-b-ilai» u b) ↔ c%3 = 0 := by
  simp [span,«rabbi-meir»,«rabbi-yehudah-b-ilai»]
  constructor
  · rintro ⟨u,h⟩; omega
  · intro h; exact ⟨5*c/3,by omega⟩

theorem opposite (u a b d e : Nat) (hu : 0 < u)
    (m : span «rabbi-meir» u a) (y : span «rabbi-yehudah-b-ilai» u b)
    (hm : builds «rabbi-meir» 4 d) (hy : builds «rabbi-yehudah-b-ilai» 4 e) :
    e < d ∧ a < b := by
  rw [(recover _ _).1] at hm
  rw [(recover _ _).2] at hy
  have := widths u a b m y; omega
end Talmud.WellBoards
