import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 111a:10. Rabbi Elazar distinguishes Ulla’s posthumous arrival from being received in life.
MODEL: Compare the relevant reception with death, leaving earlier visits and equal timestamps outside the comparison. Arrival alone cannot identify the order.
-/
namespace Talmud.UllaArrivalOrder
open Catalog

def test (v w : Person) (l : Prop) (a d : Nat) := v=«rabbi-elazar-b-pedat» ∧ w=«ulla» ∧ ((l ∧ a<d) ∨ (¬l ∧ d<a))

theorem criterion (a d : Nat) :
    (test «rabbi-elazar-b-pedat» «ulla» True a d ∨ test «rabbi-elazar-b-pedat» «ulla» False a d) ↔ a≠d := by
  simp [test,«rabbi-elazar-b-pedat»,«ulla»] at * <;> grind

theorem boundary (a d t : Nat) (h : test «rabbi-elazar-b-pedat» «ulla» False a d) (q : t≤a) :
    test «rabbi-elazar-b-pedat» «ulla» True (a-t) d ↔ a-d<t := by
  simp [test,«rabbi-elazar-b-pedat»,«ulla»] at * <;> grind

end Talmud.UllaArrivalOrder
