import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:8:6. Rabbi Yohanan and Rabbi Elazar differ on the surplus of the tenth of an ephah.
MODEL: Mark the portion routed to voluntary offerings in units of value. Distinguish the surplus from a separated shekel after death and assume no third destination.
-/
namespace Talmud.TenthEphahDisposition
open Catalog

def test (v : Person) (s x : Nat) := (v=«rabbi-yochanan-b-napacha» ∧ x=0) ∨ (v=«rabbi-elazar-b-pedat» ∧ x=s)

theorem criterion (s x : Nat) :
    (test «rabbi-yochanan-b-napacha» s x ∧ test «rabbi-elazar-b-pedat» s x) ↔ s=0 ∧ x=0 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (s x y : Nat) (h : test «rabbi-yochanan-b-napacha» s x) (q : test «rabbi-elazar-b-pedat» s y) :
    y-x=s ∧ (∀ z : Nat, test «rabbi-yochanan-b-napacha» (s+z) x ∧ test «rabbi-elazar-b-pedat» (s+z) (y+z)) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.TenthEphahDisposition
