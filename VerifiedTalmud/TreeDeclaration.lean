import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:9:1. Meir and the anonymous three-tree rule.
MODEL: upward closed counts and a separate explicit land purchase.
No tenant or disputed boundary case is included.
-/
namespace Talmud.TreeDeclaration
open Catalog

def reads (v : Option Person) (n : Nat) (land : Prop) :=
  0 < n ∧ (land ∨ 3 ≤ n ∨ (v = some «rabbi-meir» ∧ 2 ≤ n))

theorem difference (n : Nat) (l : Prop) :
    ¬(reads (some «rabbi-meir») n l ↔ reads none n l) ↔ n = 2 ∧ ¬l := by
  simp [reads]
  grind

theorem valueOfLand (n : Nat) :
    (reads (some «rabbi-meir») n True ∧ ¬reads (some «rabbi-meir») n False) ↔ n=1 := by
  simp [reads]
  omega

theorem split (a b : Nat) (x : 0<a) (y : 0<b) :
    (reads (some «rabbi-meir») (a+b) False ∧
      ¬reads (some «rabbi-meir») a False ∧ ¬reads (some «rabbi-meir») b False) ↔
      a=b ∧ b=1 := by
  simp [reads]
  omega

end Talmud.TreeDeclaration
