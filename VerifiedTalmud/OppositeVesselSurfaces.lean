import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:4:8. Samuel bar Berekhiah proposes two vessels with complementary surface purity. The Gemara questions this reading of a single vessel.
MODEL: Compare ordered pairs by interior and exterior purity. Treat a vessel as having one fixed status for each surface.
-/
namespace Talmud.OppositeVesselSurfaces
open Catalog

def test (v : Person) (inside outside otherInside otherOutside : Prop) := v=«rebbi-samuel-b-berekhiah» ∧ inside ∧ ¬outside ∧ ¬otherInside ∧ otherOutside

theorem criterion (i o a b : Prop) (h : test «rebbi-samuel-b-berekhiah» i o a b) :
    ¬(i ↔ a) ∧ ¬(o ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (i o a b : Prop) (h : test «rebbi-samuel-b-berekhiah» i o a b) :
    test «rebbi-samuel-b-berekhiah» b a o i ∧ ¬test «rebbi-samuel-b-berekhiah» a b i o := by
  simp [test] at * <;> grind

end Talmud.OppositeVesselSurfaces
