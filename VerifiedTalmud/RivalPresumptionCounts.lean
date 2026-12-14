import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 64b:19-20. Rav Huna’s explanation is distinguished from Rav Ashi’s by deaths after betrothal alone or due to an unrelated fall.
MODEL: Count disjoint examples included only on the broader reading. This compares historical attributions without endorsing their causal premises.
-/
namespace Talmud.RivalPresumptionCounts
open Catalog

def test (v : Person) (b f c n : Nat) := v=«rav-huna» ∧ n=c ∨ v=«rav-ashi» ∧ n=c+b+f

theorem criterion (b f c n m : Nat) (h : test «rav-huna» b f c n) (q : test «rav-ashi» b f c m) :
    m-n=b+f ∧ (n=m ↔ b=0 ∧ f=0) := by
  simp [test,«rav-huna»,«rav-ashi»] at * <;> grind

theorem boundary (b f c n m t : Nat) (h : test «rav-huna» b f c n) (q : test «rav-ashi» b f c m) :
    n<t ∧ t≤m ↔ n<t ∧ t-n≤b+f := by
  simp [test,«rav-huna»,«rav-ashi»] at * <;> grind

end Talmud.RivalPresumptionCounts
