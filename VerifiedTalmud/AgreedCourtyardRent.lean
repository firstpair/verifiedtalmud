import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 65a:5-6. Rava enforces the accepted twelve rather than the customary ten after the assumed offset is disallowed.
MODEL: Compare agreement with repricing at market in whole dinars. Hold the offset fully reversed.
-/
namespace Talmud.AgreedCourtyardRent
open Catalog

def test (v : Person) (marketReading : Prop) (agreed ordinary recovered : Nat) := v=«rava» ∧ (marketReading ∧ recovered=ordinary ∨ ¬marketReading ∧ recovered=agreed)

theorem criterion (a o x y : Nat) (_h : test «rava» False a o x) (_k : test «rava» True a o y) :
    y+2=x ↔ o+2=a := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (_h : test «rava» False 12 10 x) (_k : test «rava» True 12 10 y) :
    5*x=6*y ∧ y<x := by
  simp [test] at * <;> grind

end Talmud.AgreedCourtyardRent
