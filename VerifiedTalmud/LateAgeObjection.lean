import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 2:1:8. Rabbi Hanina ben Antigonos challenges inference about an older person from age alone.
MODEL: Use fifty and sixty as reported cutoffs and compare only whether an event occurs beyond them. No biological or causal claim.
-/
namespace Talmud.LateAgeObjection
open Catalog

def test (v : Person) (a t : Nat) := v=«rabbi-hanina-b-antigonos» ∧ (t<a)

theorem criterion (a b : Nat) (h : test «rabbi-hanina-b-antigonos» a 60) (q : a≤b) :
    test «rabbi-hanina-b-antigonos» b 60 ∧ test «rabbi-hanina-b-antigonos» b 50 := by
  simp [test] at * <;> grind

theorem boundary (a : Nat) :
    test «rabbi-hanina-b-antigonos» a 50 ∧ ¬test «rabbi-hanina-b-antigonos» a 60 ↔ 51≤a ∧ a≤60 := by
  simp [test] at * <;> grind

end Talmud.LateAgeObjection
