import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:2:8. Rabbi Zeira treats the city gate as the courtyard entrance for the incident on the road.
MODEL: Measure successive points along a route and compare with an actual entrance farther on.
-/
namespace Talmud.SandalGateEndpoint
open Catalog

def test (v : Person) (g x : Nat) := v=«rav-zera» ∧ (x≤g)

theorem criterion (g h x : Nat) :
    test «rav-zera» h x ∧ ¬test «rav-zera» g x ↔ g<x ∧ x≤h := by
  simp [test] at * <;> grind

theorem boundary (g x k : Nat) (h : test «rav-zera» g x) :
    test «rav-zera» g (x+k) ↔ k≤g-x := by
  simp [test] at * <;> grind

end Talmud.SandalGateEndpoint
