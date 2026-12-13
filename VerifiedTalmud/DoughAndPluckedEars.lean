import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:2:3. Rabbi Yohanan’s exemption for ears gathered for dough is discussed with a remainder qualification and a direct eating exception.
MODEL: Use the later qualification in the discussion of the report, not as the speaker’s own addition. Fix a nonempty crop and positive collection.
-/
namespace Talmud.DoughAndPluckedEars
open Catalog

def test (v : Person) (d : Prop) (c n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (0<c ∧ c≤n ∧ (d → c<n))

theorem criterion (c n : Nat) :
    test «rabbi-yochanan-b-napacha» False c n ∧ ¬test «rabbi-yochanan-b-napacha» True c n ↔ 0<c ∧ c=n := by
  simp [test] at * <;> grind

theorem boundary (c n : Nat) :
    test «rabbi-yochanan-b-napacha» True c (n+1) ↔ test «rabbi-yochanan-b-napacha» False c n := by
  simp [test] at * <;> grind

end Talmud.DoughAndPluckedEars
