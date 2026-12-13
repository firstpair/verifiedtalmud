import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 19a:7-9. Samuel and Rav interpret the reported purity of the Temple liquids differently.
MODEL: Track susceptibility of the liquid itself i and transmission t separately. Samuel accepts the former only. Rav reads complete purity. Compare their implications for whether both dimensions can be inferred from one.
-/
namespace Talmud.LiquidTransmissionReadings
open Catalog

def test (v : Person) (i t : Prop) := v=«shmuel-(amora)» ∧ i ∧ ¬t ∨ v=«rav» ∧ ¬i ∧ ¬t

theorem criterion (i t : Prop) :
    test «shmuel-(amora)» i t ∨ test «rav» i t ↔ ¬t := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

theorem boundary (i t : Prop) (q : test «shmuel-(amora)» i t ∨ test «rav» i t) :
    (test «shmuel-(amora)» i t ↔ i) ∧ (test «rav» i t ↔ ¬i) := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

end Talmud.LiquidTransmissionReadings
