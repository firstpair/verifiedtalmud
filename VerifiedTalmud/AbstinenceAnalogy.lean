import VerifiedTalmud.Catalog

namespace Talmud.AbstinenceAnalogy
open Catalog

/- SOURCE: Taanit 11a:14–16.
MODELING: Two opposed a fortiori arguments. Test whether each characterization follows from its own wine precedent for a fast containing that deprivation. These are opening arguments before the qualifications. -/

def follows (p : Person) (wine : Prop) (sin : Prop) (holy : Prop) :=
 (p=«shmuel-(amora)» ∧ (wine ∧ sin)) ∨ (p=«rabbi-elazar-b-pedat» ∧ (wine ∧ holy))

theorem contrast (wine : Prop) (sin : Prop) (holy : Prop) : wine → ((follows «shmuel-(amora)» wine sin holy ↔ follows «rabbi-elazar-b-pedat» wine sin holy) ↔ (sin ↔ holy)) := by
  have ne : «shmuel-(amora)» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold follows; grind

theorem intersection (wine : Prop) (sin : Prop) (holy : Prop) : wine → (¬follows «shmuel-(amora)» wine sin holy ∧ ¬follows «rabbi-elazar-b-pedat» wine sin holy ↔ ¬sin ∧ ¬holy) := by
  have ne : «shmuel-(amora)» ≠ «rabbi-elazar-b-pedat» := by decide
  unfold follows; grind

end Talmud.AbstinenceAnalogy
