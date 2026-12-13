import VerifiedTalmud.Catalog

namespace Talmud.RoofSowing
open Catalog

/- SOURCE: Bava Metzia 118a:3–4.
MODELING: Represent the damaged roof by a single measured span in handbreadths. This idealization compares Rav's majority with Shmuel's four-handbreadth threshold without claiming the actual roof geometry. -/

def most (p : Person) (broken : Nat) (total : Nat) := p=rav ∧ 2*broken>total

def four (p : Person) (broken : Nat) := p=«shmuel-(amora)» ∧ broken≥4

theorem largeRoofs (broken : Nat) (total : Nat) : 8≤total → (most rav broken total → four «shmuel-(amora)» broken) ∧ four «shmuel-(amora)» 4 ∧ ¬most rav 4 total := by
  unfold most four at *
  grind

theorem exactCrossover (broken : Nat) : (most rav broken 7 ↔ four «shmuel-(amora)» broken) ∧ most rav 3 5 ∧ ¬four «shmuel-(amora)» 3 := by
  unfold most four at *
  grind

end Talmud.RoofSowing
