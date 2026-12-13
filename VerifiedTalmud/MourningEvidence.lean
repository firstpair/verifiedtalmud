import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 16a:14-17. Rabbi Elazar appeals to Aaron’s reply and rejects the proposed inference from the High Priest alone. The other reading invokes impurity.
MODEL: In a two-cause reconstruction, ordinary mourning and impurity are alternatives explaining the reported disqualification.
-/
namespace Talmud.MourningEvidence
open Catalog

def test (v : Person) (mourning impurity rejected : Prop) := v=«rabbi-elazar-b-pedat» ∧ (rejected ↔ (mourning ∨ impurity))

theorem criterion (m i r : Prop) (h : test «rabbi-elazar-b-pedat» m i r) :
    r ∧ ¬i ↔ m ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (i r : Prop) :
    test «rabbi-elazar-b-pedat» True i r ∧ test «rabbi-elazar-b-pedat» False i r ↔ i ∧ r := by
  simp [test] at * <;> grind

end Talmud.MourningEvidence
