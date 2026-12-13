import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 3:3:1. Rabbi Eliezer delays naming until baking. Rabbi Yehoshua allows designation before waiting until evening.
MODEL: Compare only timing within a single festival day. Use the start of the baked state as the cutoff.
-/
namespace Talmud.FestivalDoughOrdering
open Catalog

def test (v : Person) (d b e : Nat) := d≤e ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ b≤d ∨ v=«rabbi-yehoshua-b-hananyah»)

theorem criterion (d b e : Nat) :
    test «rabbi-yehoshua-b-hananyah» d b e ∧ ¬test «rabbi-eliezer-b-hyrcanus» d b e ↔ d≤e ∧ d<b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (b e : Nat) :
    (∃ d, test «rabbi-eliezer-b-hyrcanus» d b e) ↔ b≤e := by
  constructor
  · rintro ⟨d,h⟩
    simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at h
    omega
  · intro h
    exact ⟨b,by simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,h]⟩

end Talmud.FestivalDoughOrdering
