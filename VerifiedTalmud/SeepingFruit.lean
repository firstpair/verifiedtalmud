import VerifiedTalmud.Catalog

namespace Talmud.SeepingFruit
open Catalog
set_option autoImplicit false

def exception (p : Person) (comb eating : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∧ ¬comb ∧ eating) ∨ (p = «rabbi-eliezer-b-hyrcanus» ∧ comb)

theorem disjoint (c e : Prop) : ¬(exception «rabbi-yehudah-b-ilai» c e ∧ exception «rabbi-eliezer-b-hyrcanus» c e) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold exception at *
  grind

theorem neither (c e : Prop) :
    (¬exception «rabbi-yehudah-b-ilai» c e ∧ ¬exception «rabbi-eliezer-b-hyrcanus» c e) ↔ ¬c ∧ ¬e := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold exception at *
  grind

end Talmud.SeepingFruit
