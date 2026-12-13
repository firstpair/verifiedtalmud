import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 5b:8-10. The objection tests Rabbi Akiva’s adjacent ranks against the pairing of a derivative with its own principal shade.
MODEL: Number the four stated shades from zero to three. The two proposed principal-derivative pairs are zero with two and one with three.
-/
namespace Talmud.ShadeAdjacency
open Catalog

def test (v : Person) (principal derivative : Nat) := v=«rabbi-akiva» ∧ derivative=principal+1

theorem obstruction (p : Nat) :
    ¬test «rabbi-akiva» p (p+2) ∧ test «rabbi-akiva» p (p+1) := by
  simp [test] at * <;> omega

theorem intermediate (p d x : Nat) (h : d=p+2) :
    test «rabbi-akiva» p x ∧ test «rabbi-akiva» x d ↔ x=p+1 := by
  simp [test] at * <;> omega

end Talmud.ShadeAdjacency
