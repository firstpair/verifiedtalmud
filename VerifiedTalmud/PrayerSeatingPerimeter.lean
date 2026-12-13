import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 31b:19. Rabbi Yehoshua ben Levi infers a prohibition on sitting within four cubits of prayer.
MODEL: On a single line in whole cubits, take within to mean strictly less than four. Consider a seat between two people at prayer. No ruling on directions or measurement conventions.
-/
namespace Talmud.PrayerSeatingPerimeter
open Catalog

def test (v : Person) (x p y : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (x≤p ∧ p≤y ∧ 4≤p-x ∧ 4≤y-p)

theorem criterion (x y : Nat) :
    (∃ p : Nat, test «rabbi-yehoshua-b-levi» x p y) ↔ x+8≤y := by
  simp [test] <;> constructor
  · rintro ⟨p,h⟩
    omega
  · intro h
    exact ⟨x+4, by omega⟩

theorem boundary (x p q : Nat) (h : test «rabbi-yehoshua-b-levi» x p (x+8)) (k : test «rabbi-yehoshua-b-levi» x q (x+8)) :
    p=q ∧ p=x+4 := by
  simp [test] at * <;> grind

end Talmud.PrayerSeatingPerimeter
