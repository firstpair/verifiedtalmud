import VerifiedTalmud.Catalog

namespace Talmud.PreparatoryWork
open Catalog
set_option autoImplicit false

def allow (p : Person) (f a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ f ∧ ¬a ∨ p=«rabbi-eliezer-b-hyrcanus» ∧ f

theorem gap (f a : Prop) : (allow «rabbi-eliezer-b-hyrcanus» f a ∧ ¬allow «rabbi-yehudah-b-ilai» f a) ↔ f ∧ a := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold allow at *
  grind

theorem shared (f a : Prop) (h : allow «rabbi-yehudah-b-ilai» f a) : allow «rabbi-eliezer-b-hyrcanus» f a ∧ ¬allow «rabbi-yehudah-b-ilai» f (¬a) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold allow at *
  grind

end Talmud.PreparatoryWork
