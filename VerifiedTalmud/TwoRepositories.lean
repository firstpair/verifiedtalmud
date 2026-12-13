import VerifiedTalmud.Catalog

namespace Talmud.TwoRepositories
open Catalog

/- SOURCE: Pesachim 118b:20.
MODELING: Yosef distinguishes two depositories under the two negative clauses. -/

def pair (p : Person) (storehouse : Prop) (treasury : Prop) := p=«rav-yosef-b-chiyya» ∧ ¬storehouse ∧ ¬treasury

theorem separateForce (storehouse : Prop) (treasury : Prop) : ¬storehouse → (¬pair «rav-yosef-b-chiyya» storehouse treasury ↔ treasury) := by
  unfold pair at *
  grind

theorem noDestination (storehouse : Prop) (treasury : Prop) : pair «rav-yosef-b-chiyya» storehouse treasury → (¬storehouse → treasury) → False := by
  unfold pair at *
  grind

end Talmud.TwoRepositories
