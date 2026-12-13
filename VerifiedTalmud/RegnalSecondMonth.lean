import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:1:2. Yoḥanan links the second month and the second within the regnal year, ruling out day and weekday readings.
MODEL: Model a common absolute month with both counts starting one before the second. Explore what happens if the second reference ceases to be a month index.
-/
namespace Talmud.RegnalSecondMonth
open Catalog

def test (v : Person) (paired : Prop) (nisan regnal event : Nat) := v=«rabbi-yochanan-b-napacha» ∧ event=nisan+1 ∧ (paired → event=regnal+1)

theorem criterion (p : Prop) (n r : Nat) :
    (∃ e, test «rabbi-yochanan-b-napacha» p n r e) ↔ ¬p ∨ n=r := by
  constructor
  · rintro ⟨e,h⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨n+1,by simp [test] at * <;> grind⟩

theorem boundary (n r e : Nat) (_h : test «rabbi-yochanan-b-napacha» False n r e) :
    ¬test «rabbi-yochanan-b-napacha» True n r e ↔ r<n ∨ n<r := by
  simp [test] at * <;> grind

end Talmud.RegnalSecondMonth
