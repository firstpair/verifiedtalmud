import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 93b:13. Lot reaches Zoar at sunrise after the dawn summons and Rabbi Hanina reports five mil.
MODEL: Treat the reported walk as a continuous itinerary split at an intermediate point in whole mil. No general claim about everyone’s speed.
-/
namespace Talmud.ZoarDawnStages
open Catalog

def test (v : Person) (a b : Nat) := v=«lot» ∧ (a+b=5)

theorem criterion (a b : Nat) (h : test «lot» a b) :
    (3≤a ↔ b≤2) ∧ (3≤b ↔ a≤2) := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «lot» a b) (q : test «lot» c d) (k : a<c) :
    d<b ∧ b-d=c-a := by
  simp [test] at * <;> grind

end Talmud.ZoarDawnStages
