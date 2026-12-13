import VerifiedTalmud.Catalog
/-! Moed Katan 26a:11–13. SOURCE: three officers arrive with garments torn.
MODEL: hearing a single reported utterance, with the same officers reporting
it again. The king first hears it at the report. -/
namespace Talmud.TornGarments
open Catalog

def prior (p : Person) := p = «eliakim» ∨ p = «shevna» ∨ p = «joahe-son-of-asaph»
def due (p : Person) := (prior p ∨ p = «hezekiah») ∧ ¬ prior p

theorem priorCancels (p : Person) (h : prior p) : ¬due p :=
  fun a => a.2 h

theorem officers : ¬due «eliakim» ∧ ¬due «shevna» ∧ ¬due «joahe-son-of-asaph» :=
  ⟨priorCancels _ (.inl rfl), priorCancels _ (.inr (.inl rfl)),
   priorCancels _ (.inr (.inr rfl))⟩

theorem newHearer : due «hezekiah» :=
  ⟨.inr rfl, by unfold prior; decide⟩

theorem onlyKing (p : Person) : due p ↔ p = «hezekiah» := by
  constructor
  · exact fun h => h.1.resolve_left h.2
  · rintro rfl
    exact newHearer

end Talmud.TornGarments
