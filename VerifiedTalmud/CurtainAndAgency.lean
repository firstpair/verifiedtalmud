import VerifiedTalmud.Catalog

namespace Talmud.CurtainAndAgency
open Catalog

/- SOURCE: Bava Metzia 59a:7–8.
MODELING: Separate direct reckoning from the curtain image. The labels concern the predicates attributed to the speakers, without any claim about practical consequences. -/

inductive Case where | wrong | robbery | worship | other
open Case
def direct (p : Person) (c : Case) :=
  p = «rabbi-elazar-b-pedat» ∧ c = wrong
def reaches (p : Person) (c : Case) :=
  p = «rabbi-abahu» ∧ (c = wrong ∨ c = robbery ∨ c = worship)

theorem difference (c : Case) :
    (reaches «rabbi-abahu» c ∧ ¬ direct «rabbi-elazar-b-pedat» c) ↔
    c = robbery ∨ c = worship := by
  cases c <;> simp [reaches,direct]

theorem commonWitness (c : Case) :
    (reaches «rabbi-abahu» c ∧ direct «rabbi-elazar-b-pedat» c) ↔ c = wrong := by
  cases c <;> simp [reaches,direct]

end Talmud.CurtainAndAgency
