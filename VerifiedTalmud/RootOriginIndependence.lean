import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:1:5. Rabbi Zeira grounds the demand for growth from one’s own soil independently of the view about mutual nourishment.
MODEL: Represent the rival root theories by their two evaluations of outside growth. Compare clearance of the soil requirement alone.
-/
namespace Talmud.RootOriginIndependence
open Catalog

def test (v : Person) (r a b : Prop) := v=«rav-zera» ∧ (((r → ¬a) ∧ (¬r → ¬b)))

theorem criterion (a b : Prop) :
    test «rav-zera» True a b ∧ test «rav-zera» False a b ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    ((test «rav-zera» True a b ↔ test «rav-zera» False a b) ↔ (a ↔ b)) := by
  simp [test] at * <;> grind

end Talmud.RootOriginIndependence
