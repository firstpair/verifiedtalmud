import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 86a:1-2. The objection to Rav Sheshet’s correction asks if the reported liability follows another authority than Rabbi Shimon.
MODEL: Represent leaving the family domain as necessary on the cited reading. Check whether the contrary report can be placed under that reading. Avoid attributing a definite ruling to the alternative group.
-/
namespace Talmud.DistinctBaraitaResolution
open Catalog

def test (v w : Person) (s d l : Prop) := v=«rav-sheshet» ∧ w=«shimon-bar-yochai» ∧ (s → l → d)

theorem criterion (s l : Prop) :
    (test «rav-sheshet» «shimon-bar-yochai» s False l ∧ l) ↔ l ∧ ¬s := by
  simp [test,«rav-sheshet»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s d l : Prop) (h : test «rav-sheshet» «shimon-bar-yochai» s d l) :
    (¬test «rav-sheshet» «shimon-bar-yochai» True d l ↔ l ∧ ¬d ∧ ¬s) ∧ (s ∧ ¬d → ¬l) := by
  simp [test,«rav-sheshet»,«shimon-bar-yochai»] at * <;> grind

end Talmud.DistinctBaraitaResolution
