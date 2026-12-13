import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 59a:19. The ruling follows Rav Pappa and Rav Huna son of Rav Yehoshua for Aramean palms and the Exilarch for Persian palms.
MODEL: Use the English explanation of the two bases as land loss and individual value, taking both valuations as inputs.
-/
namespace Talmud.PalmAssessmentChoice
open Catalog

def test (v : Person) (p : Prop) (l t a : Nat) := (v=«rav-pappa» ∨ v=«rav-huna-b-r-yehoshua») ∧ ((¬p ∧ a=l) ∨ (p ∧ a=t))

theorem criterion (l t a : Nat) (h : test «rav-pappa» False l t a) :
    test «rav-huna-b-r-yehoshua» True l t a ↔ l=t := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (l t a b : Nat) (h : test «rav-pappa» False l t a) (k : test «rav-huna-b-r-yehoshua» True l t b) :
    b-a=t-l ∧ a-b=l-t := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.PalmAssessmentChoice
