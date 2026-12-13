import VerifiedTalmud.Catalog

namespace Talmud.OmerDualObligation
open Catalog

/- SOURCE: Jerusalem Talmud Challah 1:3:8.
MODELING: Read exemption here as the negation of dough liability only. Do not infer that the Mishnah denies tithes. -/

def akivaCase (p : Person) (dough : Prop) (tithe : Prop) := p=Person.akiva ∧ dough ∧ tithe

def mishnah (dough : Prop) := ¬dough

theorem independentObjection (dough : Prop) (tithe : Prop) : mishnah dough → ¬akivaCase Person.akiva dough tithe ∧ ¬akivaCase Person.akiva dough True := by
  unfold akivaCase mishnah at *
  grind

theorem nonexhaustiveReadings (dough : Prop) (tithe : Prop) : ¬mishnah dough ∧ ¬akivaCase Person.akiva dough tithe ↔ dough ∧ ¬tithe := by
  unfold akivaCase mishnah at *
  grind

end Talmud.OmerDualObligation
