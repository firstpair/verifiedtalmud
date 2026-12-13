import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryMethod
open Catalog

/- SOURCE: Shabbat 11b:8–10.
MODELING: Treat Meir's exemption as known only for an atypical method, as Abaye urges. Test whether that alone determines the pouch example. The initial prohibition is common. -/

def known (p : Person) (habitual : Prop) (exempt : Prop) := p=abaye ∧ (¬habitual → exempt)

def broad (p : Person) (exempt : Prop) := p=«rabbi-meir» ∧ exempt

theorem unjustifiedExtension (habitual : Prop) (exempt : Prop) : known abaye habitual exempt ∧ ¬broad «rabbi-meir» exempt ↔ habitual ∧ ¬exempt := by
  unfold known broad at *
  grind

theorem indeterminacy (habitual : Prop) : habitual → known abaye habitual True ∧ known abaye habitual False := by
  unfold known at *
  grind

end Talmud.OrdinaryMethod
