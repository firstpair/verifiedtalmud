import VerifiedTalmud.Catalog

namespace Talmud.OmittedRecital
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 12:3:1.
MODELING: Represent the three acts by propositions. In the listed single omissions, both require shoe removal, and Eliezer also requires spitting. No additional procedural conditions are tested. -/

def valid (p : Person) (remove spit : Prop) :=
  remove ∧ (spit ∨ p=Person.akiva)

theorem disagreement (r s : Prop) :
    (valid Person.akiva r s ∧ ¬valid Person.eliezer r s) ↔ r ∧ ¬s := by
  have e : Person.eliezer ≠ Person.akiva := by decide
  unfold valid
  grind

theorem separate :
    ¬∃ f : Nat → Prop, ∀ r s c : Bool, (r && s || r && c || s && c) = true →
      (f (r.toNat+s.toNat+c.toNat) ↔ valid Person.akiva (r=true) (s=true)) := by
  rintro ⟨f,h⟩
  have a := h true true false rfl
  have b := h false true true rfl
  simp [valid] at a b
  contradiction

theorem inclusion (r s : Prop) (h : valid Person.eliezer r s) :
    valid Person.akiva r s := by
  exact ⟨h.1,Or.inr rfl⟩

end Talmud.OmittedRecital
