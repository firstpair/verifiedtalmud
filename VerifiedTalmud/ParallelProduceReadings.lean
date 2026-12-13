import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 39a:1. Shmuel directs Rav Anan to use the same reading in both cases. Mar’s lenient version distinguishes gathering by one’s own hand.
MODEL: Compare the permission sets of a purchase-only text and a text also allowing gathering by another. Hold personal gathering excluded.
-/
namespace Talmud.ParallelProduceReadings
open Catalog

def test (v : Person) (recipient : Person) (lenient gathering personal : Prop) := v=«shmuel-(amora)» ∧ recipient=«rav-anan» ∧ (¬gathering ∨ lenient ∧ ¬personal)

theorem criterion (g p : Prop) :
    test «shmuel-(amora)» «rav-anan» True g p ∧ ¬test «shmuel-(amora)» «rav-anan» False g p ↔ g ∧ ¬p := by
  simp [test,«shmuel-(amora)»,«rav-anan»] at * <;> grind

theorem boundary (g p : Prop) :
    (∀ l : Prop, test «shmuel-(amora)» «rav-anan» l g p) ↔ ¬g := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h l
    simp [test,h]

end Talmud.ParallelProduceReadings
