import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 5:10:2. Rabbi Yoḥanan’s reported ruling assigns leftover food to her. The widow clause also gives her the worn garments.
MODEL: The married woman’s clothing clause is transmitted both ways. Let that assignment vary. Aggregate values in a common unit.
-/
namespace Talmud.FoodAndCloth
open Catalog

def test (v : Person) (food clothes hers : Nat) (widow wifeKeeps : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (((widow ∨ wifeKeeps) ∧ hers=food+clothes) ∨ (¬widow ∧ ¬wifeKeeps ∧ hers=food))

theorem robust (f c h : Nat) (w : Prop) :
    (test «rabbi-yochanan-b-napacha» f c h w True ∧ test «rabbi-yochanan-b-napacha» f c h w False) ↔ h=f+c ∧ (w ∨ c=0) := by
  simp [test] at * <;> grind

theorem identify (f c h : Nat) (w k : Prop) (x : test «rabbi-yochanan-b-napacha» f c h w k) :
    h>f ↔ c>0 ∧ (w ∨ k) := by
  simp [test] at * <;> grind

end Talmud.FoodAndCloth
