import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22b:4. Elimelech’s death is described through Naomi’s loss and paired with the converse example from Rachel.
MODEL: Test two rival generalizations of the baraita about the primary mourner. One direction concerns a wife bereaved by her husband, the other a husband bereaved by his wife. Treat the examples as constraints on a rule, not exclusive claims about grief.
-/
namespace Talmud.ReciprocalMourningExamples
open Catalog

def test (v z : Person) (w h : Prop) := v=«elimelekh1» ∧ z=«naomi» ∧ (w ∧ h)

theorem criterion (w h : Prop) :
    ¬test «elimelekh1» «naomi» w (¬w) ∧ ¬test «elimelekh1» «naomi» (¬h) h := by
  simp [test,«elimelekh1»,«naomi»] at * <;> grind

theorem boundary (w h a b : Prop) :
    test «elimelekh1» «naomi» (w ∨ a) (h ∨ b) ∧ ¬test «elimelekh1» «naomi» w h ↔ (¬w ∨ ¬h) ∧ (¬w → a) ∧ (¬h → b) := by
  simp [test,«elimelekh1»,«naomi»] at * <;> grind

end Talmud.ReciprocalMourningExamples
