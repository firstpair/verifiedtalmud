import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:5:10. Zakkai requires a quarter-log of added water against any amount in the first reading, regardless of vessel size.
MODEL: Test one corresponding quarter-log case in sixteenths of a log, leaving other quantities aside.
-/
namespace Talmud.QuartariusInVessels
open Catalog

def test (v : Person) (first : Prop) (added : Nat) := v=«rabbi-zakkai» ∧ (first ∧ 0<added ∨ ¬first ∧ 4≤added)

theorem criterion (a : Nat) :
    test «rabbi-zakkai» True a ∧ ¬test «rabbi-zakkai» False a ↔ 1≤a ∧ a≤3 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (_h : test «rabbi-zakkai» True a) (_k : ¬test «rabbi-zakkai» False a) :
    test «rabbi-zakkai» False (a+b) ↔ 4-a≤b := by
  simp [test] at * <;> grind

end Talmud.QuartariusInVessels
