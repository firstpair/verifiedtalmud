import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 16a:19. Amemar allows a new panel of three to release. The objection concerning a deceased member is read as continuing until replacement.
MODEL: Test the replacement route with a pool of distinct other judges and an actual release decision.
-/
namespace Talmud.ReplacementRelease
open Catalog

def test (v : Person) (pool unavailable : Nat) (decision : Prop) := v=«amemar» ∧ 3≤pool-unavailable ∧ decision

theorem criterion (p u : Nat) (d : Prop) :
    test «amemar» p u d ∧ ¬test «amemar» p (u+1) d ↔ p=u+3 ∧ d := by
  simp [test] at * <;> grind

theorem boundary (p u : Nat) :
    test «amemar» p u True ∧ ¬test «amemar» p u False ↔ u+3≤p := by
  simp [test] at * <;> grind

end Talmud.ReplacementRelease
