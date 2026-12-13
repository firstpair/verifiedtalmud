import VerifiedTalmud.Catalog

namespace Talmud.RolloverUnsupportedClaim
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:5:13.
MODELING: Read Yose ben Abun's question on betrothal and waiting for levirate marriage as rhetorical. Test only the possibility of attaching an extra matter under the analogy. -/

def ordinary (standalone : Prop) := standalone

def expanded (p : Person) (oathAvailable : Prop) (standalone : Prop) (included : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (standalone ∨ (oathAvailable ∧ included))

theorem necessaryWitness (oathAvailable : Prop) (standalone : Prop) (included : Prop) : expanded «rebbi-yose-b-rebbu-abun» oathAvailable standalone included ∧ ¬ordinary standalone ↔ oathAvailable ∧ included ∧ ¬standalone := by
  unfold ordinary expanded at *
  grind

theorem lostAnchor (oathAvailable : Prop) (standalone : Prop) (included : Prop) : expanded «rebbi-yose-b-rebbu-abun» oathAvailable standalone included → (expanded «rebbi-yose-b-rebbu-abun» False standalone included ↔ standalone) := by
  unfold expanded at *
  grind

end Talmud.RolloverUnsupportedClaim
