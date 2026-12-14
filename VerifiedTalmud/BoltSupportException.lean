import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 102a:5-7. Rava’s door condition is reconciled with Rabbi Tavla’s silence by the strength of the fastening.
MODEL: Assume a dragged bolt attached at the door or to the side. Distinguish an adequate door tie from a suspension able to lift the bolt. The latter is the explanation given for the apparent exception.
-/
namespace Talmud.BoltSupportException
open Catalog

def test (v w : Person) (d h l : Prop) := v=«rava» ∧ w=«rabbi-tavla» ∧ ((d ∧ h ∨ l))

theorem criterion (d h : Prop) :
    test «rava» «rabbi-tavla» d h True ∧ ¬test «rava» «rabbi-tavla» d h False ↔ ¬d ∨ ¬h := by
  simp [test,«rava»,«rabbi-tavla»] at * <;> grind

theorem boundary (h l : Prop) :
    (test «rava» «rabbi-tavla» True h l ↔ test «rava» «rabbi-tavla» False h l) ↔ l ∨ ¬h := by
  simp [test,«rava»,«rabbi-tavla»] at * <;> grind

end Talmud.BoltSupportException
