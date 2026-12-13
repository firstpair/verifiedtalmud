import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 5:4:4. Rabbi Yonah offers assistance as repayable and calls it a gift after acceptance.
MODEL: Compare effective debt-free transfers by direct gift or the reported sequence. Treat willingness to accept under each description separately.
-/
namespace Talmud.DignifiedTransfer
open Catalog

def test (v : Person) (loan gift waive staged : Prop) := v=«rabbi-yonah» ∧ (staged ∧ loan ∧ waive ∨ ¬staged ∧ gift)

theorem criterion (l g w : Prop) :
    test «rabbi-yonah» l g w True ∧ ¬test «rabbi-yonah» l g w False ↔ l ∧ ¬g ∧ w := by
  simp [test] at * <;> grind

theorem boundary (l g : Prop) :
    (∀ w : Prop, test «rabbi-yonah» l g w True ↔ test «rabbi-yonah» l g w False) ↔ ¬l ∧ ¬g := by
  constructor
  · intro h
    have q := h True
    have k := h False
    simp [test] at * <;> grind
  · intro h w
    simp [test,h.1,h.2]

end Talmud.DignifiedTransfer
