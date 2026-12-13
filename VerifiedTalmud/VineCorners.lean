import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 5:4:2. Yose ben Hanina and Shmuel on the central vine. The computation omits four corners.
MODEL: Keep the two central conditions distinct before applying the seven-by-seven count.
-/
namespace Talmud.VineCorners
open Catalog

def condition (v : Person) (middle surrounded : Prop) :=
  if v = «shmuel-(amora)» then surrounded else middle

def count (n : Nat) := n*n - 4

theorem compare (m s : Prop) (h : s → m) :
    (condition «rabbi-yose-b-chanina» m s ↔ condition «shmuel-(amora)» m s) ↔
      (m → s) := by
  simp [condition, «rabbi-yose-b-chanina», «shmuel-(amora)»]
  grind

theorem uniqueSize (n : Nat) : count n = 45 ↔ n = 7 := by
  constructor
  · intro h
    unfold count at h
    by_cases a : n ≤ 6
    · have k := Nat.mul_le_mul a a; omega
    by_cases b : 8 ≤ n
    · have k := Nat.mul_le_mul b b; omega
    omega
  · rintro rfl; decide

theorem conditionalSize (m s : Prop) (n : Nat) :
    (condition «rabbi-yose-b-chanina» m s ∧ condition «shmuel-(amora)» m s ∧ count n = 45)
    ↔ m ∧ s ∧ n = 7 := by
  simp [condition, «rabbi-yose-b-chanina», «shmuel-(amora)», uniqueSize]

end Talmud.VineCorners
