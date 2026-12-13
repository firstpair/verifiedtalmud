import VerifiedTalmud.Catalog

namespace Talmud.JerusalemOffice
open Catalog

/- SOURCE: Kiddushin 76b:8.
MODELING: Abaye restricts the inference from public appointment to Jerusalem. The qualification here concerns pedigree in this discussion, separate from general competence in civil adjudication. -/

def restricted (p : Person) (appointed : Prop) (jerusalem : Prop) (qualified : Prop) := p=abaye ∧ (appointed ∧ jerusalem → qualified)

def universal (appointed : Prop) (qualified : Prop) := appointed → qualified

theorem counterexampleLocation (appointed : Prop) (jerusalem : Prop) (qualified : Prop) : restricted abaye appointed jerusalem qualified ∧ ¬universal appointed qualified ↔ appointed ∧ ¬jerusalem ∧ ¬qualified := by
  unfold restricted universal at *
  grind

theorem insideTheCity (appointed : Prop) (jerusalem : Prop) (qualified : Prop) : jerusalem → (restricted abaye appointed jerusalem qualified ↔ universal appointed qualified) ∧ restricted abaye False jerusalem True := by
  unfold restricted universal at *
  grind

end Talmud.JerusalemOffice
