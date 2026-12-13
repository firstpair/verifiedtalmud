import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 3b:13-15. Rabbi Yohanan’s concern about earlier produce is defended by the inward rim of a baseless basket.
MODEL: Compare the base-only concern with including rim retention. The latter extension is the proposed reconciliation of the two settings alone and absence of both is modeled as absence of this rationale.
-/
namespace Talmud.RimRetentionDispute
open Catalog

def test (v : Person) (r b i : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (b ∨ r ∧ i)

theorem criterion (b i : Prop) :
    test «rabbi-yochanan-b-napacha» True b i ∧ ¬test «rabbi-yochanan-b-napacha» False b i ↔ ¬b ∧ i := by
  simp [test] at * <;> grind

theorem boundary (r b : Prop) :
    ¬test «rabbi-yochanan-b-napacha» r b False ↔ ¬b := by
  simp [test] at * <;> grind

end Talmud.RimRetentionDispute
