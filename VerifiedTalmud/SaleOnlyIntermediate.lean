import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 60b:9. Rav Adda bar Ahava describes Rabbi Shimon’s permission and prohibition as reaching both drinking and benefit.
MODEL: Track whether permission covers drinking and whether it covers benefit. Contrast decisions compatible with this description and a weaker ordering admitting sale alone.
-/
namespace Talmud.SaleOnlyIntermediate
open Catalog

def test (v : Person) (r d b : Prop) := v=«shimon-bar-yochai» ∧ ((d → b) ∧ (r → (b → d)))

theorem criterion (d b : Prop) :
    test «shimon-bar-yochai» False d b ∧ ¬test «shimon-bar-yochai» True d b ↔ b ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (r d b : Prop) (h : test «shimon-bar-yochai» r d b) (k : test «shimon-bar-yochai» r (¬d) (¬b)) :
    test «shimon-bar-yochai» True d b ∧ (d ↔ b) := by
  simp [test] at * <;> grind

end Talmud.SaleOnlyIntermediate
