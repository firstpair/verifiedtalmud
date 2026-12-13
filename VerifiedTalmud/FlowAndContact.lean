import VerifiedTalmud.Catalog

namespace Talmud.FlowAndContact
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:9:4.
MODELING: Keep the earlier displacement of every drop distinct from permission to touch the flow. Compare the Caesarean reports and the closing baraita's prohibition. -/

def strict (p : Person) (moved : Prop) (permission : Prop) := p=«rabbi-yochanan-b-napacha» ∧ moved ∧ ¬permission

def lenient (p : Person) (moved : Prop) (permission : Prop) := p=«rabbi-yose-b-chanina» ∧ moved ∧ permission

theorem evidenceOfDisplacement (moved : Prop) : moved → strict «rabbi-yochanan-b-napacha» moved False ∧ lenient «rabbi-yose-b-chanina» moved True := by
  unfold strict lenient at *
  grind

theorem testingTheBaraita (moved : Prop) (permission : Prop) : (strict «rabbi-yochanan-b-napacha» moved permission ∨ lenient «rabbi-yose-b-chanina» moved permission) → (¬permission ↔ strict «rabbi-yochanan-b-napacha» moved permission ∧ ¬lenient «rabbi-yose-b-chanina» moved permission) := by
  unfold strict lenient at *
  grind

end Talmud.FlowAndContact
