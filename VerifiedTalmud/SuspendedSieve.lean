import VerifiedTalmud.Catalog

namespace Talmud.SuspendedSieve
open Catalog
set_option autoImplicit false

def feasible (p : Person) (ready hangFestival useSabbath : Prop) :=
  (ready ∨ hangFestival) ∧ (hangFestival ∨ useSabbath → p = «rabbi-eliezer-b-hyrcanus»)

theorem gap (r h s : Prop) (q : Person) (other : q ≠ «rabbi-eliezer-b-hyrcanus») : (feasible «rabbi-eliezer-b-hyrcanus» r h s ∧ ¬feasible q r h s) ↔ h ∨ (r ∧ s) := by
  unfold feasible at *
  grind

theorem common (r h s : Prop) (q : Person) (other : q ≠ «rabbi-eliezer-b-hyrcanus») : (feasible «rabbi-eliezer-b-hyrcanus» r h s ∧ feasible q r h s) ↔ r ∧ ¬h ∧ ¬s := by
  unfold feasible at *
  grind

end Talmud.SuspendedSieve
