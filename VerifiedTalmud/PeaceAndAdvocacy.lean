import VerifiedTalmud.Catalog

namespace Talmud.PeaceAndAdvocacy
open Catalog

/- SOURCE: Bava Batra 10a:11.
MODELING: Read Elazar son of Yosei’s pairing of homiletic benefits as jointly following either of the two stated acts. Do not infer exclusivity. -/

def account (p : Person) (charity : Prop) (kindness : Prop) (peace : Prop) (advocacy : Prop) := p=«rabbi-elazar-b-yose» ∧ (charity ∨ kindness → peace ∧ advocacy)

theorem separateActs (charity : Prop) (kindness : Prop) (peace : Prop) (advocacy : Prop) : account «rabbi-elazar-b-yose» charity kindness peace advocacy ↔ (charity → peace ∧ advocacy) ∧ (kindness → peace ∧ advocacy) := by
  unfold account at *
  grind

theorem jointNecessity (charity : Prop) (kindness : Prop) (peace : Prop) (advocacy : Prop) : account «rabbi-elazar-b-yose» charity kindness peace advocacy → ¬peace ∨ ¬advocacy → ¬charity ∧ ¬kindness := by
  unfold account at *
  grind

end Talmud.PeaceAndAdvocacy
