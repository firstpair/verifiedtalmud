import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:1:1. Rabbi Eliezer and Rabbi Yehoshua disagree over retrospective offerings after a lineage discovery, with a physical defect separately excluded.
MODEL: Calculate surviving offerings in a batch affected by one of the two discoveries alone. The flag marks the lineage case.
-/
namespace Talmud.PriestStatusVersusDefect
open Catalog

def test (v : Person) (g : Prop) (n x : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ x=0 ∨ v=«rabbi-yehoshua-b-hananyah» ∧ ((g ∧ x=n) ∨ (¬g ∧ x=0))

theorem criterion (g : Prop) (n x : Nat) :
    test «rabbi-eliezer-b-hyrcanus» g n x ∧ test «rabbi-yehoshua-b-hananyah» g n x ↔ x=0 ∧ (¬g ∨ n=0) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (g : Prop) (n x y : Nat) (q : test «rabbi-eliezer-b-hyrcanus» g n x) (h : test «rabbi-yehoshua-b-hananyah» g n y) (k : 0<n) :
    x≤y ∧ (x<y ↔ g) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.PriestStatusVersusDefect
