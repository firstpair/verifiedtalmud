import VerifiedTalmud.Catalog

namespace Talmud.RepeatedOfferingWord
open Catalog
set_option autoImplicit false

def reading (p : Person) (a s o : Prop) := (p=«shmuel-(amora)» ∧ ¬a ∧ s ∧ o) ∨ (p=«rav-huna-b-r-yehoshua» ∧ a ∧ s ∧ ¬o)

theorem commonCase (a s o b t : Prop) (x : reading «shmuel-(amora)» a s o) (h : reading «rav-huna-b-r-yehoshua» b s t) : s ∧ (o ↔ ¬t) ∧ (a ↔ ¬b) := by
  have distinct : «shmuel-(amora)» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold reading at *
  grind

theorem diagnostic (a s o : Prop) (h : reading «shmuel-(amora)» a s o ∨ reading «rav-huna-b-r-yehoshua» a s o) : s ∧ (o ↔ ¬a) ∧ (¬o ↔ reading «rav-huna-b-r-yehoshua» a s o) := by
  have distinct : «shmuel-(amora)» ≠ «rav-huna-b-r-yehoshua» := by decide
  unfold reading at *
  grind

end Talmud.RepeatedOfferingWord
