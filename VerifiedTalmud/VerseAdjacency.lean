import VerifiedTalmud.Catalog

namespace Talmud.VerseAdjacency
open Catalog

/- SOURCE: Yevamot 97a:18–20.
MODELING: Compare the two scopes of the additional clause itself. Encountered denotes the prior relation at issue under Yehuda, pending a levirate bond to the father under Shmuel. Set aside all other prohibitions. -/

def seen (p : Person) (encountered : Prop) := p=«rabbi-yehudah-b-ilai» ∧ encountered

def eligible (p : Person) (pending : Prop) := p=«shmuel-(amora)» ∧ pending

theorem crossingScopes (encountered : Prop) (pending : Prop) : ¬(seen «rabbi-yehudah-b-ilai» encountered ↔ eligible «shmuel-(amora)» pending) ↔ (encountered ∧ ¬pending) ∨ (pending ∧ ¬encountered) := by
  unfold seen eligible at *
  grind

theorem noUnconditionalInclusion  : (seen «rabbi-yehudah-b-ilai» True ∧ ¬eligible «shmuel-(amora)» False) ∧ (eligible «shmuel-(amora)» True ∧ ¬seen «rabbi-yehudah-b-ilai» False) := by
  unfold seen eligible at *
  grind

end Talmud.VerseAdjacency
