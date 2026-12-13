import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 105b:14–16, 106a:1 and 106b:5–10.
MODEL: One damaged central plot, four immediate neighbors and other equal
plots. All are comparable and whole. No answer is given to the boundary
questions about one furrow, an intervening plot or a different blight.
The sowing calendars are compared in half-month slots, not elapsed days.
-/

namespace Talmud.DistrictLoss
open Catalog

def district (sage : Person) (near otherHit otherSafe : Nat) : Prop :=
  (sage = «rav-yehudah-b-yechezkel» ∧
    2 * (1 + near + otherHit) > 5 + otherHit + otherSafe) ∨
  (sage = «ulla» ∧ near = 4)

theorem surroundedOnly (hit safe : Nat) :
    (district «ulla» 4 hit safe ∧ ¬ district «rav-yehudah-b-yechezkel» 4 hit safe) ↔
    safe ≥ hit + 5 := by
  simp [district, «ulla», «rav-yehudah-b-yechezkel»]
  omega

theorem valleyOnly (near hit safe : Nat) (hn : near ≤ 4) :
    (district «rav-yehudah-b-yechezkel» near hit safe ∧ ¬ district «ulla» near hit safe) ↔
    near ≤ 3 ∧ 2 * near + hit ≥ safe + 4 := by
  simp [district, «ulla», «rav-yehudah-b-yechezkel»]
  omega

theorem minimumSize (hit safe : Nat) (h : hit + safe < 5) (near : Nat)
    (hu : district «ulla» near hit safe) :
    district «rav-yehudah-b-yechezkel» near hit safe := by
  simp [district, «ulla», «rav-yehudah-b-yechezkel»] at hu ⊢
  omega

theorem equalTotals :
    district «ulla» 4 0 5 ∧ ¬ district «ulla» 3 1 4 ∧
    ¬ district «rav-yehudah-b-yechezkel» 4 0 5 ∧
    ¬ district «rav-yehudah-b-yechezkel» 3 1 4 := by
  unfold district
  decide

theorem localMajority :
    district «rav-yehudah-b-yechezkel» 2 0 0 ∧ ¬ district «ulla» 2 0 0 := by
  unfold district
  decide

/-- Compare the two positions on whether a regional loss supports a reduction. -/
def deduction (sage : Person) (cash regional : Bool) : Prop :=
  regional = true ∧
  (sage = «rava» ∨ (sage = «rabbi-yehudah-b-ilai» ∧ cash = false))

theorem riverCase (cash regional : Bool) :
    (deduction «rava» cash regional ∧ ¬ deduction «rabbi-yehudah-b-ilai» cash regional) ↔
    cash = true ∧ regional = true := by
  cases cash <;> cases regional <;> unfold deduction <;> decide

/-- Half-month 0 begins Tishrei. The three calendars concern early crops. -/
def sowing (sage : Person) (slot : Nat) : Prop :=
  (sage = «rabbi-yehudah-b-ilai» ∧ slot < 4) ∨
  ((sage = «rabbi-meir» ∨ sage = «rabbi-shimon-b-menasya») ∧ 1 ≤ slot ∧ slot < 5) ∨
  (sage = «shimon-bar-yochai» ∧ 2 ≤ slot ∧ slot < 6)

theorem commonWindow (t : Nat) :
    (sowing «rabbi-yehudah-b-ilai» t ∧ sowing «rabbi-meir» t ∧
     sowing «rabbi-shimon-b-menasya» t ∧ sowing «shimon-bar-yochai» t) ↔
    t = 2 ∨ t = 3 := by
  simp [sowing, «rabbi-yehudah-b-ilai», «rabbi-meir», «rabbi-shimon-b-menasya»,
    «shimon-bar-yochai»]
  omega

theorem latestOnly (t : Nat) :
    (sowing «shimon-bar-yochai» t ∧ ¬ sowing «rabbi-shimon-b-menasya» t ∧
      ¬ sowing «rabbi-yehudah-b-ilai» t) ↔ t = 5 := by
  simp [sowing, «rabbi-yehudah-b-ilai», «rabbi-meir», «rabbi-shimon-b-menasya»,
    «shimon-bar-yochai»]
  omega

theorem tooLate (t : Nat) (h : t ≥ 6) : ∀ sage, ¬ sowing sage t := by
  intro sage
  unfold sowing
  omega

end Talmud.DistrictLoss
