import VerifiedTalmud.Catalog

namespace Talmud.FaceExceptions
open Catalog
set_option autoImplicit false

/- Track only two exception types, washing the face and wearing sandals.
   The flags are the roles stated in the text. -/
def exceptionCase (p : Person) (king bride mother face : Prop) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ ((face ∧ (king ∨ bride)) ∨ (¬face ∧ mother))

theorem distinguishing (k b m : Prop) :
    (exceptionCase «rabbi-eliezer-b-hyrcanus» k b m True ↔
      exceptionCase «rabbi-eliezer-b-hyrcanus» k b m False) ↔ ((k ∨ b) ↔ m) := by
  simp [exceptionCase]

theorem no_general_waiver :
    ¬∃ role : Prop → Prop → Prop → Prop, ∀ k b m f,
      exceptionCase «rabbi-eliezer-b-hyrcanus» k b m f ↔ role k b m := by
  rintro ⟨r,h⟩
  have a := h True False False True
  have b := h True False False False
  simp [exceptionCase] at a b
  contradiction

theorem indistinguishable (m f : Prop) :
    exceptionCase «rabbi-eliezer-b-hyrcanus» True False m f ↔
    exceptionCase «rabbi-eliezer-b-hyrcanus» False True m f := by
  simp [exceptionCase]

end Talmud.FaceExceptions
