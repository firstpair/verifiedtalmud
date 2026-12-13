import VerifiedTalmud.Catalog

namespace Talmud.PepperHousehold
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 1:10:4.
MODELING: Compare the report of Gamliel’s household with Yose’s restriction. Treat the household practice as permitted for purposes of the objection. -/

def practice (p : Person) (household : Prop) (permitted : Prop) := p=«rabban-gamliel» ∧ (household → permitted)

def answer (p : Person) (ordinary : Prop) (permitted : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (ordinary → ¬permitted)

theorem necessaryDistinction (household : Prop) (ordinary : Prop) (permitted : Prop) : practice «rabban-gamliel» household permitted → answer «rebbi-yose-b-rebbu-abun» ordinary permitted → household → ¬ordinary := by
  unfold practice answer at *
  grind

theorem compatibilityTest (household : Prop) (ordinary : Prop) (permitted : Prop) : household → (practice «rabban-gamliel» household permitted ∧ answer «rebbi-yose-b-rebbu-abun» ordinary permitted ↔ permitted ∧ ¬ordinary) := by
  unfold practice answer at *
  grind

end Talmud.PepperHousehold
