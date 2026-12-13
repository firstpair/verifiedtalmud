import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 2a:7-8. Rabbi Judah’s priest requirement for the three-person panel contrasts with nine plus a priest for land.
MODEL: Model minimum capacity to choose a panel from priests and other qualified judges. Allow additional priests to fill ordinary seats.
-/
namespace Talmud.MovableValuationPanel
open Catalog

def test (v : Person) (l : Prop) (p o : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<p ∧ ((l ∧ 10≤p+o) ∨ (¬l ∧ 3≤p+o)))

theorem criterion (p o : Nat) :
    test «rabbi-yehudah-b-ilai» False p o ∧ ¬test «rabbi-yehudah-b-ilai» True p o ↔ 0<p ∧ 3≤p+o ∧ p+o≤9 := by
  simp [test] at * <;> grind

theorem boundary (p o : Nat) (q : test «rabbi-yehudah-b-ilai» False p o) (k : p+o=3) :
    test «rabbi-yehudah-b-ilai» True p (o+7) ∧ ¬test «rabbi-yehudah-b-ilai» True p (o+6) := by
  simp [test] at * <;> grind

end Talmud.MovableValuationPanel
