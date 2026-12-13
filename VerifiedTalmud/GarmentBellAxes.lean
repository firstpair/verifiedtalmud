import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:1:4. Rabbi Ila’s garment attachment rule is illustrated by bells and the discussion separately distinguishes clappers.
MODEL: For bells on clothing versus the neck, use attachment a to predict permission p and the presence of a clapper c to predict susceptibility s. Model the initial distinction without resolving the later challenge.
-/
namespace Talmud.GarmentBellAxes
open Catalog

def test (v : Person) (a c p s : Prop) := v=«rabbi-ila-jerusalem» ∧ ((a ↔ p) ∧ (c ↔ s))

theorem criterion (a c p s : Prop) (q : test «rabbi-ila-jerusalem» a c p s) :
    test «rabbi-ila-jerusalem» (¬a) c (¬p) s ∧ ¬test «rabbi-ila-jerusalem» (¬a) c p (¬s) := by
  simp [test] at * <;> grind

theorem boundary (a c p s : Prop) (q : test «rabbi-ila-jerusalem» a c p s) :
    (p ↔ s) ↔ (a ↔ c) := by
  simp [test] at * <;> grind

end Talmud.GarmentBellAxes
