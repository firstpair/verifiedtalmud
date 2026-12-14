import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 4a:8. One interpretation combines many small deeds into a large account.
MODEL: Use a hypothetical additive threshold for two batches each individually below it, with no claim of actual divine weights.
-/
namespace Talmud.AggregatedSmallMerits
open Catalog

def test (a b t : Nat) := a<t ∧ b<t ∧ t≤a+b

theorem criterion (a b t : Nat) (q : test a b t) :
    0<a ∧ 0<b ∧ (t≤2*a ∨ t≤2*b) := by
  simp [test] at * <;> grind

theorem boundary (a b t x : Nat) (q : test a b t) :
    test (a-x) b t ↔ x≤a+b-t := by
  simp [test] at * <;> grind

end Talmud.AggregatedSmallMerits
