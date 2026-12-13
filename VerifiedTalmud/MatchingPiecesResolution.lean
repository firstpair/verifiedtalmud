import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 40a:4-5. Pappa requires evidence per fish and reconciles one sign among a hundred by matching the pieces.
MODEL: Treat a matched group as one identified fish and unmatched pieces as needing separate evidence. Assume no accidental fit, as in the reply.
-/
namespace Talmud.MatchingPiecesResolution
open Catalog

def test (v : Person) (matched : Prop) (pieces marked : Nat) := v=«rav-pappa» ∧ 0<marked ∧ marked≤pieces ∧ (matched ∨ marked=pieces)

theorem criterion (p m : Nat) :
    test «rav-pappa» True p m ∧ ¬test «rav-pappa» False p m ↔ 0<m ∧ m<p := by
  simp [test] at * <;> grind

theorem boundary (p : Nat) (_h : 1<p) (m : Prop) :
    test «rav-pappa» m p 1 ↔ m := by
  simp [test] at * <;> grind

end Talmud.MatchingPiecesResolution
