import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 8:7:3. Rabbi Abbahu qualifies the criticism as wine with excessive sleep. A short rest is then defended.
MODEL: Use an unspecified excess threshold, with no medical conclusion.
-/
namespace Talmud.SleepAndConcentration
open Catalog

def test (v : Person) (wine : Prop) (sleep limit : Nat) := v=«rabbi-abahu» ∧ wine ∧ limit<sleep

theorem criterion (w : Prop) (s l k : Nat) (h : test «rabbi-abahu» w s l) :
    ¬test «rabbi-abahu» w (s-k) l ↔ s-l≤k := by
  simp [test] at * <;> grind

theorem boundary (w : Prop) (s l k : Nat) :
    ¬test «rabbi-abahu» w s l ∧ test «rabbi-abahu» w (s+k) l ↔ w ∧ s≤l ∧ l-s<k := by
  simp [test] at * <;> grind

end Talmud.SleepAndConcentration
