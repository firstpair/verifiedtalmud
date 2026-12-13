import VerifiedTalmud.Catalog

namespace Talmud.ExchangeProofReading
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 4:1:4.
MODELING: Samuel’s burden of proving soundness when the cow was taken. Use a single fracture and count the animal unsound from that instant. -/

def sufficient (p : Person) (transfer : Nat) (fracture : Nat) (found : Nat) := p=«shmuel-(amora)» ∧ transfer<fracture ∧ fracture≤found

theorem necessityOfInterval (transfer : Nat) (fracture : Nat) (found : Nat) : sufficient «shmuel-(amora)» transfer fracture found → transfer<found := by
  unfold sufficient at *
  grind

theorem evidenceGap (transfer : Nat) (found : Nat) : transfer<found → sufficient «shmuel-(amora)» transfer (transfer+1) found ∧ ¬sufficient «shmuel-(amora)» transfer transfer found := by
  unfold sufficient at *
  grind

end Talmud.ExchangeProofReading
