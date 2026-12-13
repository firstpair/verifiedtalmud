import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:7:3. The first paired-role case counts once for Rabbi Yishmael and twice for Rabbi Akiva. The second counts twice for both.
MODEL: Sum independent files of those two kinds only, following the explicit Jerusalem attribution.
-/
namespace Talmud.PairedRoleCounts
open Catalog

def test (v : Person) (first second total : Nat) := (v=«rabbi-yishmael-b-elisha» ∧ total=first+2*second) ∨ (v=«rabbi-akiva» ∧ total=2*(first+second))

theorem criterion (f s a b : Nat) (h : test «rabbi-yishmael-b-elisha» f s a) (k : test «rabbi-akiva» f s b) :
    b-a=f ∧ 2*a-b=2*s := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (f s a b : Nat) (h : test «rabbi-yishmael-b-elisha» f s a) (k : test «rabbi-akiva» f s b) :
    a≤b ∧ b≤2*a ∧ (b=2*a ↔ s=0) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.PairedRoleCounts
