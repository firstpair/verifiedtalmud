import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 58a:9-11. Rabbi Yohanan reports Rabbi Yose son of Rabbi Yehuda’s concession about ground, explained by a reduced altar.
MODEL: Use one dimension from a common origin, comparing old and new footprints on solid ground. Exclude a tunnel and what remains part of the altar.
-/
namespace Talmud.ReducedAltarFootprint
open Catalog

def test (v w : Person) (s : Prop) (a b x : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yose-b-yehudah» ∧ (s ∧ b≤x ∧ x<a)

theorem criterion (s : Prop) (a b : Nat) :
    (∃ x, test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» s a b x) ↔ s ∧ b<a := by
  constructor
  · rintro ⟨x,q⟩
    simp [test] at q
    grind
  · rintro ⟨k,h⟩
    exact ⟨b, rfl, rfl, k, Nat.le_refl b, h⟩

theorem boundary (s : Prop) (a b x : Nat) (h : test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» s a b x) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» False a b x ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» s a a x ∧ test «rabbi-yochanan-b-napacha» «rabbi-yose-b-yehudah» s a b b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.ReducedAltarFootprint
