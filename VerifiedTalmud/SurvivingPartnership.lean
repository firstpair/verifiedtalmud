import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 68b:1-3. A husband needs partnership, while a father may sometimes receive his authority. Ratification and silence into the next day block that route.
MODEL: Consider the cases in this baraita where the husband heard and no other impediment applies. Day zero means the hearing day.
-/
namespace Talmud.SurvivingPartnership
open Catalog

def devolves (fatherSurvives confirmed silent : Prop) (days : Nat) := fatherSurvives ∧ ¬confirmed ∧ (¬silent ∨ days=0)

theorem criterion (f c s : Prop) (d : Nat) :
    devolves f c s d ∧ ¬devolves f c s (d+1) ↔ f ∧ ¬c ∧ s ∧ d=0 := by
  simp [devolves] at * <;> grind

theorem boundary (f c s : Prop) (d : Nat) :
    (devolves f c s d ∨ devolves f c (¬s) d) ↔ f ∧ ¬c := by
  simp [devolves] at * <;> grind

end Talmud.SurvivingPartnership
