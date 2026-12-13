import VerifiedTalmud.Catalog

namespace Talmud.UnvoicedObjection
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 7:1:8.
MODELING: Reconstruct the argument from Akiva's silence conditionally. Contrary denotes a difference between the cases, available the proposed objection, and one the assumed single liability in the comparison case. -/

def exchange (p : Person) (contrary : Prop) (available : Prop) (objected : Prop) (one : Prop) := p=Person.akiva ∧ (contrary ∧ one → available) ∧ ¬objected

def expectation (available : Prop) (objected : Prop) := available → objected

theorem forceOfSilence (contrary : Prop) (available : Prop) (objected : Prop) (one : Prop) : exchange Person.akiva contrary available objected one → expectation available objected → one → ¬contrary := by
  unfold exchange expectation at *
  grind

theorem unspokenAssumption (contrary : Prop) (available : Prop) (objected : Prop) (one : Prop) : exchange Person.akiva contrary available objected one → contrary → one → available ∧ ¬expectation available objected := by
  unfold exchange expectation at *
  grind

end Talmud.UnvoicedObjection
