import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 60a:2-3. Rabbi Yehoshua ben Ḥananya’s reply follows two preparations of six months each, one in summer and one in winter.
MODEL: Model the narrative’s two successive periods without overlap. No identification of the unnamed emperor.
-/
namespace Talmud.ImperialFeasts
open Catalog

def test (v : Person) (start summer winter : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ summer=start+6 ∧ winter=summer+6

theorem span (s u w : Nat) (h : test «rabbi-yehoshua-b-hananyah» s u w) :
    w=s+12 ∧ 2*u=s+w := by
  simp [test] at * <;> omega

theorem reconstruct (s w : Nat) :
    (∃ u, test «rabbi-yehoshua-b-hananyah» s u w) ↔ w=s+12 := by
  constructor
  · rintro ⟨u,h⟩; simp [test] at h; omega
  · intro h; exact ⟨s+6,by simp [test]; omega⟩

end Talmud.ImperialFeasts
