import VerifiedTalmud.Catalog

namespace Talmud.StoredArum
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 5:2:11.
MODELING: The concern raised in explaining Yehuda’s rule. Compare reliance on a storage claim to genuine storage with a forbidden crop as alternative source. -/

def substitution (p : Person) (claimed : Prop) (stored : Prop) (forbidden : Prop) := p=«rabbi-yehudah-b-ilai» ∧ claimed ∧ forbidden ∧ ¬stored

theorem claimNotEnough (claimed : Prop) (stored : Prop) (forbidden : Prop) : claimed → (stored ↔ ¬forbidden) → (¬substitution «rabbi-yehudah-b-ilai» claimed stored forbidden ↔ stored) := by
  unfold substitution at *
  grind

theorem verificationBlocksSubstitution (claimed : Prop) (stored : Prop) (forbidden : Prop) : (claimed → stored) → ¬substitution «rabbi-yehudah-b-ilai» claimed stored forbidden := by
  unfold substitution at *
  grind

end Talmud.StoredArum
