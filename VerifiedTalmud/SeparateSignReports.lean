import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:4:7. Rabbi Yirmeya’s reported testimony discussion distinguishes two complete observations from one partial observation by each witness.
MODEL: Each witness attests up to two signs. Compare full observations with a pooled count only. Exclude later cases involving two pairs of witnesses.
-/
namespace Talmud.SeparateSignReports
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-yirmeyah» ∧ 2≤a ∧ 2≤b

theorem criterion (a b : Nat) (h : a≤2) (k : b≤2) :
    test «rabbi-yirmeyah» a b ↔ a+b=4 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (h : 0<a) (k : 0<b) :
    a+b=2 ∧ ¬test «rabbi-yirmeyah» a b ↔ a=1 ∧ b=1 := by
  simp [test] at * <;> grind

end Talmud.SeparateSignReports
