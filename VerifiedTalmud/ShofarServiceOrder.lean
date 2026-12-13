import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 4:8:1-2. Rabbi Yohanan explains the delayed shofar by the recognizable liturgical sequence.
MODEL: Use strictly ordered service stages ending with renewed prayer at the sounding. Compare only with sounding before the readings.
-/
namespace Talmud.ShofarServiceOrder
open Catalog

def test (v : Person) (s p t r : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (s<p ∧ p<t ∧ t<r)

theorem criterion (s p t r : Nat) (h : test «rabbi-yochanan-b-napacha» s p t r) :
    s+3≤r ∧ ¬test «rabbi-yochanan-b-napacha» s p t s := by
  simp [test] at * <;> grind

theorem boundary (s p t r : Nat) (h : test «rabbi-yochanan-b-napacha» s p t r) :
    r=s+3 ↔ p=s+1 ∧ t=p+1 ∧ r=t+1 := by
  simp [test] at * <;> grind

end Talmud.ShofarServiceOrder
