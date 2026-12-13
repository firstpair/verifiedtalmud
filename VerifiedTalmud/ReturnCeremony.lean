import VerifiedTalmud.Catalog

namespace Talmud.ReturnCeremony
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:5:3.
MODELING: Yose son of Abun extends the ceremony to a family separation. Track the shared direction of the public declaration for either context. -/

def departure (property : Prop) (family : Prop) (reversal : Prop) := (property ∨ family) ∧ ¬reversal

def returnRule (p : Person) (property : Prop) (family : Prop) (reversal : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (property ∨ family) ∧ reversal

theorem contextInsufficient (property : Prop) (family : Prop) (reversal : Prop) : property ∨ family → (departure property family reversal ↔ ¬returnRule «rebbi-yose-b-rebbu-abun» property family reversal) := by
  unfold departure returnRule at *
  grind

theorem reversalSymmetry (property : Prop) (family : Prop) (reversal : Prop) : departure property family reversal ↔ returnRule «rebbi-yose-b-rebbu-abun» property family (¬reversal) := by
  unfold departure returnRule at *
  grind

end Talmud.ReturnCeremony
