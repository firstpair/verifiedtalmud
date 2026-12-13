import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 29a:12-15. The fiery models and the list of matters shown to Moses overlap at the lampstand.
MODEL: Treat the lists as finite inventories of distinct subjects. Only the lampstand is shared. The second list has three subjects or four with the additional report. Count distinct subjects, not events.
-/
namespace Talmud.MosesTwoDemonstrations
open Catalog

def test (v : Person) (a : Prop) (x y : Nat) := v=«moses» ∧ (((a ∧ x=4) ∨ (¬a ∧ x=3)) ∧ y+1=3+x)

theorem criterion (a : Prop) (x y : Nat) (h : test «moses» a x y) :
    5≤y ∧ y≤6 ∧ (a ↔ y=6) := by
  simp [test] at * <;> grind

theorem boundary (x y a b : Nat) (p : test «moses» False x y) (q : test «moses» True a b) :
    b=y+1 ∧ y-x=b-a ∧ b-a=2 := by
  simp [test] at * <;> grind

end Talmud.MosesTwoDemonstrations
