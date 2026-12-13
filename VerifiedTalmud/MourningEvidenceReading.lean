import VerifiedTalmud.Catalog

namespace Talmud.MourningEvidenceReading
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:1:1.
MODELING: In peaceful circumstances compare the ordinary account with Yehuda's additional necessary signs. Do not treat the signs as sufficient outside that setting. -/

def ordinary (peaceful : Prop) := peaceful

def strict (p : Person) (peaceful : Prop) (tears : Prop) (torn : Prop) := p=«rabbi-yehudah-b-ilai» ∧ peaceful ∧ tears ∧ torn

theorem limitOfAddedEvidence (peaceful : Prop) (tears : Prop) (torn : Prop) : ordinary peaceful ∧ ¬strict «rabbi-yehudah-b-ilai» peaceful tears torn ↔ peaceful ∧ (¬tears ∨ ¬torn) := by
  unfold ordinary strict at *
  grind

theorem oneSignCannotCompensate (peaceful : Prop) (tears : Prop) (torn : Prop) : ¬(tears ↔ torn) → ¬strict «rabbi-yehudah-b-ilai» peaceful tears torn ∧ ¬strict «rabbi-yehudah-b-ilai» peaceful torn tears := by
  unfold strict at *
  grind

end Talmud.MourningEvidenceReading
