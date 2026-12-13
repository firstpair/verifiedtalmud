import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 8a:14-18. The discussion tests Rami bar Ḥama’s inference from an apparently redundant clause against a purchase interpretation.
MODEL: Track two necessary interpretive steps only. Do not resolve the subsequent argument.
-/
namespace Talmud.ScopeOfLifting
open Catalog

def test (v : Person) (redundant find : Prop) := v=«rami-b-hama» ∧ redundant ∧ find

theorem alternative (r f : Prop) :
    (r ∧ ¬test «rami-b-hama» r f) ↔ r ∧ ¬f := by
  simp [test] at * <;> grind

theorem cases (a b x y : Prop) (h : ¬test «rami-b-hama» a b) (k : ¬test «rami-b-hama» x y) :
    test «rami-b-hama» (a ∨ x) (b ∨ y) ↔ a ∧ y ∨ b ∧ x := by
  simp [test] at * <;> grind

end Talmud.ScopeOfLifting
