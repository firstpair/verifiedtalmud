import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 8b:4-5. Rav Sheshet’s Sabbath document ruling is qualified through the analogy with Rava’s request to another writer.
MODEL: Compare only access to the cited exception, requiring the qualifying purchase and an indirect request.
-/
namespace Talmud.SyrianPurchase
open Catalog

def test (v : Person) (qualifying indirect : Prop) := v=«rav-sheshet» ∧ qualifying ∧ indirect

theorem necessity (q i : Prop) :
    (q ∧ ¬test «rav-sheshet» q i) ↔ q ∧ ¬i := by
  simp [test] at * <;> grind

theorem independent (q i : Prop) (h : test «rav-sheshet» q i) :
    ¬test «rav-sheshet» (¬q) i ∧ ¬test «rav-sheshet» q (¬i) := by
  simp [test] at * <;> grind

end Talmud.SyrianPurchase
