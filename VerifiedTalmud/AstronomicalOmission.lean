import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 75a:2-4. Bar Kappara’s transmitted censure distinguishes one who can calculate seasons and constellations yet does not.
MODEL: Apply the stated conditional separately to independent opportunities. No converse about obligations.
-/
namespace Talmud.AstronomicalOmission
open Catalog

def test (v : Person) (able used : Prop) := v=«bar-kappara» ∧ able ∧ ¬used

theorem aggregate (a b x y : Prop) :
    (test «bar-kappara» (a ∨ b) (x ∨ y)) ↔ (test «bar-kappara» a x ∨ test «bar-kappara» b y) ∧ ¬x ∧ ¬y := by
  simp [test] at * <;> grind

theorem masked (a b : Prop) (h : a) :
    test «bar-kappara» a False ∧ ¬test «bar-kappara» (a ∨ b) True := by
  simp [test] at * <;> grind

end Talmud.AstronomicalOmission
