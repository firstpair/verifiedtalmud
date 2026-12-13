import VerifiedTalmud.Catalog

namespace Talmud.NamesakeAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:1:20.
MODELING: Alexandri’s prefect is not identified with any particular ruler. Human denotes rescue of the human namesake. Divine denotes the stronger namesake condition. -/

def inference (p : Person) (human : Prop) (divine : Prop) (analogy : Prop) (deliverance : Prop) := p=«rabbi-alexandri» ∧ (human ∧ divine ∧ analogy → deliverance)

theorem costOfDenial (human : Prop) (divine : Prop) (analogy : Prop) (deliverance : Prop) : inference «rabbi-alexandri» human divine analogy deliverance → human → divine → ¬deliverance → ¬analogy := by
  unfold inference at *
  grind

theorem noConverse (analogy : Prop) (deliverance : Prop) : deliverance → inference «rabbi-alexandri» False False analogy deliverance := by
  unfold inference at *
  grind

end Talmud.NamesakeAnalogy
