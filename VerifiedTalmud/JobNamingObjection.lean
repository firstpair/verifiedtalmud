import VerifiedTalmud.Catalog

namespace Talmud.JobNamingObjection
open Catalog

/- SOURCE: Bava Batra 15a:15–16.
MODELING: Samuel bar Nahmani’s exchange. Test the force of narrative introduction versus personal and geographical particulars. Neither premise is adopted as historical proof. -/

def opening (p : Person) (introduced : Prop) (real : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (introduced → real)

def details (introduced : Prop) (named : Prop) (located : Prop) (real : Prop) := introduced ∧ named ∧ located → real

theorem counterexampleWindow (introduced : Prop) (named : Prop) (located : Prop) (real : Prop) : introduced → ¬real → (¬opening «rabbi-shmuel-b-nahmani» introduced real ∧ details introduced named located real ↔ ¬named ∨ ¬located) := by
  unfold opening details at *
  grind

theorem fullSpecification (introduced : Prop) (named : Prop) (located : Prop) (real : Prop) : named → located → (opening «rabbi-shmuel-b-nahmani» introduced real ↔ details introduced named located real) := by
  unfold opening details at *
  grind

end Talmud.JobNamingObjection
