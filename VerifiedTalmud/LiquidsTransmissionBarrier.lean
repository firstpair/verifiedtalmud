import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 16a:4. Rav reads purity literally and Shmuel limits it to nontransmission.
MODEL: Track susceptibility and power to transmit separately for these liquids. No decision on the unresolved textual objection.
-/
namespace Talmud.LiquidsTransmissionBarrier
open Catalog

def test (v : Person) (s t : Prop) := ¬t ∧ (v=«rav» ∧ ¬s ∨ v=«shmuel-(amora)» ∧ s)

theorem criterion (s t : Prop) :
    ¬test «rav» s t ∧ ¬test «shmuel-(amora)» s t ↔ t := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s t : Prop) (q : test «rav» s t ∨ test «shmuel-(amora)» s t) :
    (test «rav» s t ↔ test «shmuel-(amora)» (¬s) t) ∧ ¬t ∧ ¬test «rav» s True ∧ ¬test «shmuel-(amora)» s True := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.LiquidsTransmissionBarrier
