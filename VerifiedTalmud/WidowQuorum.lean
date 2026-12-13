import VerifiedTalmud.Catalog

namespace Talmud.WidowQuorum
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:1:12.
MODELING: Combine the ten-person condition derived by Eleazar son of Yose with Judah bar Pazi’s inclusion of a widower and widow. Count eligible participants abstractly without deciding who counts. Distinguish the seven-day institution from the blessing. -/

def quorum (source : Person) (n : Nat) :=
  source = «rabbi-elazar-b-yose» ∧ 10 ≤ n
def covered (p : Person) (widowed : Prop) := ¬widowed ∨ p = «rabbi-yehudah-b-pazi»

theorem deficit (n extra : Nat) :
    quorum «rabbi-elazar-b-yose» (n + extra) ↔ 10 - n ≤ extra := by
  simp [quorum]
  <;> omega

theorem loss (n left : Nat) (h : quorum «rabbi-elazar-b-yose» n) :
    ¬ quorum «rabbi-elazar-b-yose» (n-left) ↔ n-10 < left := by
  simp [quorum] at *
  <;> omega

theorem scopeGap (w : Prop) (n : Nat) :
    ((covered «rabbi-yehudah-b-pazi» w ∧ quorum «rabbi-elazar-b-yose» n)
    ∧ ¬(¬w ∧ quorum «rabbi-elazar-b-yose» n)) ↔ w ∧ 10 ≤ n := by
  simp [covered,quorum]
  <;> grind

end Talmud.WidowQuorum
