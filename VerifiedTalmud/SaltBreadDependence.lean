import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 44a:1-2. Rav Ashi supplies a Genosar setting for the Mishnah’s rule exempting bread as secondary to salted food.
MODEL: Require that salt be primary s, bread incidental b and the primary blessing recited p. Model only exemption by this route.
-/
namespace Talmud.SaltBreadDependence
open Catalog

def test (v : Person) (s b p : Prop) := v=«rav-ashi» ∧ (s ∧ b ∧ p)

theorem criterion (s b : Prop) :
    test «rav-ashi» s b True ∧ ¬test «rav-ashi» s b False ↔ s ∧ b := by
  simp [test] at * <;> grind

theorem boundary (s b p : Prop) (q : test «rav-ashi» s b p) :
    ¬test «rav-ashi» s (¬b) p ∧ ¬test «rav-ashi» (¬s) b p := by
  simp [test] at * <;> grind

end Talmud.SaltBreadDependence
