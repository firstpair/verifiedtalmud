import VerifiedTalmud.Catalog

namespace Talmud.MarksAndClaimants
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 2:8:2.
MODELING: Compare the marked-object scope reported by Rav with Yehuda's dispensation for a scholar and Huna's exception for bundled coins. Separate the object's having a mark from the claimant's need to state it. -/

def objectScope (p : Person) (mark : Prop) := p=rav ∧ mark

def claimRoute (p : Person) (scholar : Prop) (statesMark : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (scholar ∨ statesMark)

def untouched (p : Person) (coins : Prop) := p=«rav-huna» ∧ coins

theorem barriersRemain (scholar : Prop) (mark : Prop) (coins : Prop) (statesMark : Prop) : scholar → (objectScope rav mark ∧ claimRoute «rav-yehudah-b-yechezkel» scholar statesMark ∧ ¬untouched «rav-huna» coins ↔ mark ∧ ¬coins) := by
  unfold objectScope claimRoute untouched at *
  grind

theorem effectOfDispensation (scholar : Prop) (mark : Prop) (coins : Prop) (statesMark : Prop) : objectScope rav mark ∧ claimRoute «rav-yehudah-b-yechezkel» scholar statesMark ∧ ¬untouched «rav-huna» coins ∧ ¬statesMark ↔ mark ∧ scholar ∧ ¬coins ∧ ¬statesMark := by
  unfold objectScope claimRoute untouched at *
  grind

end Talmud.MarksAndClaimants
