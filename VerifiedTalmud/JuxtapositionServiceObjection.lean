import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22b:15-18. The Gemara objects that the juxtaposition used for the sanction should transfer invalidation of service too.
MODEL: Model the objection only. Both features hold in the wine case. Require transfer of the sanction s and let u indicate that the same analogy also carries invalidation i.
-/
namespace Talmud.JuxtapositionServiceObjection
open Catalog

def test (u s i : Prop) := s ∧ (u → i)

theorem criterion (s i : Prop) :
    test False s i ∧ ¬test True s i ↔ s ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (u i : Prop) (h : test u True i) :
    (¬i → ¬u) ∧ (test (¬u) True i ↔ i) := by
  simp [test] at * <;> grind

end Talmud.JuxtapositionServiceObjection
