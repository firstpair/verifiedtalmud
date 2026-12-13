import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 42b:12-13. Rabbi Shimon distinguishes by responsibility for replacing consecrated property.
MODEL: For two otherwise actionable claims let a and b mark replacement liability and x and y the oath outcomes. The mishna’s undifferentiated exemption sets both outcomes false.
-/
namespace Talmud.ConsecratedLiabilityContrast
open Catalog

def test (v : Person) (a b x y : Prop) := v=«shimon-bar-yochai» ∧ (((a ↔ x) ∧ (b ↔ y)))

theorem criterion (a b x y : Prop) (h : test «shimon-bar-yochai» a b x y) :
    (x ∧ ¬y ↔ a ∧ ¬b) ∧ ((x ↔ y) ↔ (a ↔ b)) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    (∃ o : Prop, test «shimon-bar-yochai» a b o o) ∧ ¬test «shimon-bar-yochai» a b False False ↔ a ∧ b := by
  constructor
  · rintro ⟨z,h⟩
    simp [test] at * <;> grind
  · intro h
    refine ⟨⟨True,?_⟩,?_⟩ <;> simp [test] at * <;> grind

end Talmud.ConsecratedLiabilityContrast
