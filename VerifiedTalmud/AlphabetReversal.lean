import VerifiedTalmud.Catalog

namespace Talmud.AlphabetReversal
open Catalog

/- SOURCE: Shabbat 31a:5.
MODELING: Model the objection in Hillel’s alphabet demonstration. A test uses the first day’s oral label as a trusted standard. It establishes dependence of this objection on testimony without proving every further teaching. -/

def objects (teacher : Person) (trust : Prop) (first second : Nat → Nat) :=
  teacher=Person.hillel ∧ trust ∧ ∃ x, first x ≠ second x

theorem same (f g : Nat → Nat) : ¬objects Person.hillel True f g ↔ f=g := by
  simp [objects,funext_iff]

theorem untrusted (f g : Nat → Nat) (t : Prop) (h : f≠g) : ¬objects Person.hillel t f g ↔ ¬t := by
  simp [objects,funext_iff] at *
  grind

end Talmud.AlphabetReversal
