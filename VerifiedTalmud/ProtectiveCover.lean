import VerifiedTalmud.Catalog

namespace Talmud.ProtectiveCover
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:2:14.
MODELING: Compare the healed-site report transmitted by Yose son of Abun with the broader protection formulation. Apply Tanhuma’s vine exception separately as a limit on the broader reading. This is a textual comparison only. -/

def narrow (p : Person) (healed : Prop) (guard : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ healed ∧ guard

def broad (guard : Prop) (vine : Prop) := guard ∧ ¬vine

theorem broaderReport (healed : Prop) (guard : Prop) (vine : Prop) : ¬vine → (broad guard vine ∧ ¬narrow «rebbi-yose-b-rebbu-abun» healed guard ↔ guard ∧ ¬healed) := by
  unfold narrow broad at *
  grind

theorem classifyingTheException (healed : Prop) (guard : Prop) (vine : Prop) : (vine → ¬guard) → narrow «rebbi-yose-b-rebbu-abun» healed guard → broad guard vine := by
  unfold narrow broad at *
  grind

end Talmud.ProtectiveCover
