import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 37b:9. Rav Ashi answers the counterexample about separate deposits by distinguishing a shepherd unaware of delivery.
MODEL: Model the stated basis for a duty to distinguish depositors, retaining separate deposits and adding knowledge. The earlier ruling is variably attributed to Rava or Rav Pappa.
-/
namespace Talmud.ShepherdNoticeException
open Catalog

def test (v : Person) (s k : Prop) := v=«rav-ashi» ∧ (s ∧ k)

theorem criterion (s k : Prop) :
    s ∧ ¬test «rav-ashi» s k ↔ s ∧ ¬k := by
  simp [test] at * <;> grind

theorem boundary (s k : Prop) :
    (test «rav-ashi» s k ↔ test «rav-ashi» (¬s) k) ↔ ¬k := by
  simp [test] at * <;> grind

end Talmud.ShepherdNoticeException
