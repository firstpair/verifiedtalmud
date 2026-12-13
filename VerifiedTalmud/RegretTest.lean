import VerifiedTalmud.Catalog

namespace Talmud.RegretTest
open Catalog
set_option autoImplicit false

def variation (p : Person) (a b e : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((a ↔ ¬b) ∧ (e → a) ∧ (e → b))

theorem uniform (a b e : Prop) (x : variation «rabbi-eliezer-b-hyrcanus» a b e) : ¬e ∧ ¬variation «rabbi-eliezer-b-hyrcanus» a b True := by
  unfold variation at *
  grind

theorem individual (a e : Prop) : (variation «rabbi-eliezer-b-hyrcanus» a True e ∨ variation «rabbi-eliezer-b-hyrcanus» a False e) ↔ ¬e := by
  unfold variation at *
  grind

end Talmud.RegretTest
