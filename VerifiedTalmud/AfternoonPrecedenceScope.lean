import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:1:16. Rabbi Nathan bar Tobi reports Rabbi Yohanan giving Minḥa priority even with time for both prayers.
MODEL: Assume both prayers due and enough time for either alone. Compare a scarcity requirement with the reported ruling. Variables are remaining time and the two durations.
-/
namespace Talmud.AfternoonPrecedenceScope
open Catalog

def test (v w : Person) (s : Prop) (t a b : Nat) := v=«rebbi-nathan-b-tobi» ∧ w=«rabbi-yochanan-b-napacha» ∧ (a≤t ∧ b≤t ∧ (s → t<a+b))

theorem criterion (t a b : Nat) :
    test «rebbi-nathan-b-tobi» «rabbi-yochanan-b-napacha» False t a b ∧ ¬test «rebbi-nathan-b-tobi» «rabbi-yochanan-b-napacha» True t a b ↔ a+b≤t := by
  simp [test,«rebbi-nathan-b-tobi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (t a b x : Nat) (h : test «rebbi-nathan-b-tobi» «rabbi-yochanan-b-napacha» True t a b) :
    test «rebbi-nathan-b-tobi» «rabbi-yochanan-b-napacha» True (t+x) a b ↔ x<a+b-t := by
  simp [test,«rebbi-nathan-b-tobi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AfternoonPrecedenceScope
