import VerifiedTalmud.Catalog

namespace Talmud.OrdinationThirdPlace
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:2:9.
MODELING: Focus on the final ordering among the three. Hanina requires Pas before him and the elder requests second if Pas or Hanina is first. Assume distinct positions numbered one to three. -/

def ranking (pas : Nat) (elder : Nat) (hanina : Nat) := 0<pas ∧ pas≤3 ∧ 0<elder ∧ elder≤3 ∧ 0<hanina ∧ hanina≤3 ∧ pas≠elder ∧ elder≠hanina ∧ pas≠hanina

def request (pas : Nat) (elder : Nat) (hanina : Nat) := pas<hanina ∧ ((pas=1 ∨ hanina=1) → elder=2)

theorem ifPasIsFirst (pas : Nat) (elder : Nat) (hanina : Nat) : ranking pas elder hanina → request pas elder hanina → pas=1 → elder=2 ∧ hanina=3 := by
  unfold ranking request at *
  grind

theorem noFirstPlaceForHanina (pas : Nat) (elder : Nat) (hanina : Nat) : ranking pas elder hanina → request pas elder hanina → hanina≠3 → elder=1 ∧ pas=2 := by
  unfold ranking request at *
  grind

end Talmud.OrdinationThirdPlace
