import VerifiedTalmud.LulavReturn
import VerifiedTalmud.Catalog

namespace Talmud.LulavRemembrance
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 3:11:1.
MODELING: Index the festival from day one. Model the country schedule before and after Yohanan ben Zakkai’s enactment separately from the first-day ownership condition. Reuse the Babylonian boat’s sequence as an illustrative ownership history only. -/

def country (p : Person) (d : Nat) :=
  1 ≤ d ∧ (d = 1 ∨ (p = «rabban-yochanan-b-zakkai» ∧ d ≤ 7))
def usable (d : Nat) (owner user : Person) := d ≠ 1 ∨ owner = user

theorem extraDays (d : Nat) :
    (country «rabban-yochanan-b-zakkai» d ∧ d ≠ 1) ↔ 2 ≤ d ∧ d ≤ 7 := by
  simp [country]
  <;> omega

theorem addedAccess (d : Nat) (owner user : Person) (h : owner ≠ user) :
    (country «rabban-yochanan-b-zakkai» d ∧ usable d owner user) ↔
      2 ≤ d ∧ d ≤ 7 := by
  simp only [usable,h,or_false]
  exact extraDays d

theorem boatComparison (d i : Nat) (h : i ≤ 3) :
    (country «rabban-yochanan-b-zakkai» d ∧ usable d (LulavReturn.owner i) Person.akiva)
    ↔ (d = 1 ∧ i = 3) ∨ (2 ≤ d ∧ d ≤ 7) := by
  unfold usable
  rw [LulavReturn.thirdTransfer]
  simp [country]
  <;> omega

theorem missingOwnership (d : Nat) :
    (∃ a b, ¬usable d a b) ↔ d = 1 := by
  constructor
  · rintro ⟨_,_,k⟩
    exact Classical.byContradiction (fun ne => k (.inl ne))
  · intro k
    exact ⟨Person.akiva,«rabban-gamliel»,by rw [k]; simp [usable]; decide⟩

end Talmud.LulavRemembrance
