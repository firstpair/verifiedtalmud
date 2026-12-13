import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 6:1:3. Zakkai counts separately for three kinds of worship in a single lapse. Yoḥanan answers with a single liability.
MODEL: Compare grouping by kind with grouping by lapse. To test the difference, partition the three reported distinct acts into one to three lapses.
-/
namespace Talmud.ThreeActsOneLapse
open Catalog

def test (v : Person) (byAct : Prop) (lapses count : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 1≤lapses ∧ lapses≤3 ∧ (byAct ∧ count=3 ∨ ¬byAct ∧ count=lapses)

theorem criterion (l a b : Nat) (_h : test «rabbi-yochanan-b-napacha» True l a) (_k : test «rabbi-yochanan-b-napacha» False l b) :
    a=b+2 ↔ l=1 := by
  simp [test] at * <;> grind

theorem boundary (l a b : Nat) (_h : test «rabbi-yochanan-b-napacha» True l a) (_k : test «rabbi-yochanan-b-napacha» False l b) :
    a=b ↔ l=3 := by
  simp [test] at * <;> grind

end Talmud.ThreeActsOneLapse
