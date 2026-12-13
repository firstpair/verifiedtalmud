import VerifiedTalmud.Catalog

namespace Talmud.SonDesignation
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:7:5.
MODELING: For the closing dispute take the consent flag as the son’s following the English reading. Other denotes satisfaction of all independent prerequisites. -/

def inclusive (p : Person) (other : Prop) := p=«rabbi-yochanan-b-napacha» ∧ other

def narrow (p : Person) (adult : Prop) (consent : Prop) (other : Prop) := p=«rabbi-shimon-b-lakish» ∧ adult ∧ consent ∧ other

theorem singleDefect (adult : Prop) (consent : Prop) (other : Prop) : inclusive «rabbi-yochanan-b-napacha» other ∧ ¬narrow «rabbi-shimon-b-lakish» adult consent other ↔ other ∧ (¬adult ∨ ¬consent) := by
  unfold inclusive narrow at *
  grind

theorem consentAlone (adult : Prop) (other : Prop) : inclusive «rabbi-yochanan-b-napacha» other ∧ ¬narrow «rabbi-shimon-b-lakish» adult True other ↔ ¬adult ∧ other := by
  unfold inclusive narrow at *
  grind

end Talmud.SonDesignation
