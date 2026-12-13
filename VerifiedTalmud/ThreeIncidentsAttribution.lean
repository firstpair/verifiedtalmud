import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:6:8. Rabbi Simon separates the Sukkot and Atonement accounts, pairing the cow incident with one or the other.
MODEL: Use arbitrary person identifiers. Do not identify historical actors from the stories.
-/
namespace Talmud.ThreeIncidentsAttribution
open Catalog

def test (v : Person) (cow feast fast : Nat) := v=«rabbi-simon» ∧ (cow=feast ∧ cow≠fast ∨ cow=fast ∧ cow≠feast)

theorem criterion (c f t : Nat) (h : test «rabbi-simon» c f t) :
    f≠t ∧ ¬(c=f ∧ c=t) := by
  simp [test] at * <;> grind

theorem boundary (f t : Nat) :
    test «rabbi-simon» f f t ∧ test «rabbi-simon» t f t ↔ f≠t := by
  simp [test] at * <;> grind

end Talmud.ThreeIncidentsAttribution
