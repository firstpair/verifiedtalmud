import VerifiedTalmud.Catalog

namespace Talmud.TwoDomains
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:1:3.
MODELING: Yehuda ben Pazi’s alternatives concern a second independent allowance. Zeira’s cited transfer restriction is taken as evidence for domain status. -/

def fork (p : Person) (domain : Prop) (second : Prop) := p=«rabbi-yehudah-b-pazi» ∧ (domain → ¬second) ∧ (¬domain → second)

def finding (p : Person) (domain : Prop) := p=«rav-zera» ∧ domain

theorem secondAllowanceExcluded (domain : Prop) (second : Prop) : fork «rabbi-yehudah-b-pazi» domain second → finding «rav-zera» domain → ¬second := by
  unfold fork finding at *
  grind

theorem reverseDiagnostic (domain : Prop) (second : Prop) : fork «rabbi-yehudah-b-pazi» domain second → (¬second ↔ finding «rav-zera» domain) := by
  unfold fork finding at *
  grind

end Talmud.TwoDomains
