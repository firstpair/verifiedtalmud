import VerifiedTalmud.Catalog

namespace Talmud.PurityRestart
open Catalog

/- SOURCE: Nazir 18b:5–7.
MODELING: Repeated contamination after a previous one. Compare day eight with the sages’ sin offering condition. Treat the additional guilt offering condition only as a bar to restarting. -/

def newSet (p : Person) (day : Nat) (sinPaid : Prop) :=
 day ≥ 8 ∧ (p=Person.eliezer ∨ sinPaid)
def restart (p : Person) (sinPaid guiltPaid : Prop) :=
 sinPaid ∧ (p≠«rabbi-yishmael-b-yohanan-b-berokah» ∨ guiltPaid)

theorem gap (d : Nat) (s : Prop) : newSet Person.eliezer d s ∧ ¬(d ≥ 8 ∧ s) ↔ d ≥ 8 ∧ ¬s := by
  unfold newSet; grind

theorem delay (d : Nat) (s g : Prop) : newSet Person.eliezer d s ∧ s ∧ ¬restart «rabbi-yishmael-b-yohanan-b-berokah» s g ↔ d ≥ 8 ∧ s ∧ ¬g := by
  unfold newSet restart at *
  grind

end Talmud.PurityRestart
