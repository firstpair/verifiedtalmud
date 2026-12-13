import VerifiedTalmud.Catalog

namespace Talmud.EstateSurplus
open Catalog

/- SOURCE: Jerusalem Ketubot 10:2:1–2. Both wives predecease the
husband. Compare the combined ketubot with court-appraised holdings.
Immi gives the incentive to endow a daughter generously. Abun limits
the special provision to cases leaving room for ordinary inheritance.
MODELING: amounts in whole dinars. Isolate the surplus test and
set the property-class question aside until the final section. -/
def surplus (a b estate : Nat) := a + b + 1 ≤ estate

def bothRules (teacher : Person) (a b estate : Nat) : Prop :=
  teacher = «rabbi-abun-jerusalem» ∧
    ∃ residue, 0 < residue ∧ a + b + residue = estate

theorem reserve_criterion (a b estate : Nat) :
    bothRules «rabbi-abun-jerusalem» a b estate ↔ surplus a b estate := by
  unfold bothRules surplus
  constructor
  · rintro ⟨_, r, pos, eq⟩
    omega
  · intro h
    exact ⟨rfl, estate - (a + b), by omega, by omega⟩

/-- A hypothetical test that covers only the endowments. The passage
raises this possibility as a question, without assigning it to Immi. -/
def incentiveAlone (cited : Person) (a b estate : Nat) : Prop :=
  cited = «rebbi-immi» ∧ a + b ≤ estate

theorem exact_exhaustion (a b estate : Nat) :
    (incentiveAlone «rebbi-immi» a b estate ∧
      ¬ bothRules «rabbi-abun-jerusalem» a b estate) ↔ estate = a + b := by
  rw [reserve_criterion]
  simp [incentiveAlone, surplus]
  omega

theorem one_more (a b : Nat) :
    ¬ bothRules «rabbi-abun-jerusalem» a b (a+b) ∧
    bothRules «rabbi-abun-jerusalem» a b (a+b+1) := by
  simp [reserve_criterion, surplus]

/- SOURCE: 10:2:1, 10:3:1. Court values count. Expected assets and
an uplift offered by the heirs do not increase current appraised assets. -/
structure Assessment where
  land : Nat
  movable : Nat
  expected : Nat
  offered : Nat

def current (s : Assessment) := s.land + s.movable

theorem apparent_surplus (a b : Nat) (s : Assessment) :
    (surplus a b (current s + s.expected + s.offered) ∧
      ¬ surplus a b (current s)) ↔
      current s ≤ a + b ∧ a + b + 1 - current s ≤ s.expected + s.offered := by
  unfold surplus
  omega

/- DISPUTE: 10:2:4. Students of Mana propose the end and Yose ben
Abun argues for the first moment. Compare the resulting tests holding
contracts and asset eligibility fixed. The students speak for themselves.
Neither catalog homonym of Mana is selected. -/
def initial (speaker : Person) (a b firstValue : Nat) : Prop :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧ surplus a b firstValue

theorem appreciation (a b early late : Nat) :
    (surplus a b late ∧ ¬ initial «rebbi-yose-b-rebbu-abun» a b early) ↔
      early ≤ a + b ∧ a + b < late := by
  simp [initial, surplus]
  omega

theorem depreciation (a b early late : Nat) :
    (initial «rebbi-yose-b-rebbu-abun» a b early ∧ ¬ surplus a b late) ↔
      late ≤ a + b ∧ a + b < early := by
  simp [initial, surplus]
  omega

/- DISPUTE: 10:3:1–2. Under Mana the dispute concerns principal.
Under Yose ben Abun it concerns the extra dinar. "Movables" is
read as permitting either kind of asset. Count only assets held.
Model Shimon under the usual bar Yohai index by convention.
The subsequent local customs are outside this comparison. -/
inductive Reading where | principal | extra (reporter : Person)
  deriving DecidableEq
open Reading

def supported : Reading → Prop
  | principal => True
  | extra reporter => reporter = «rebbi-yose-b-rebbu-abun»

def known (side : Option Person) := side = none ∨ side = some «shimon-bar-yochai»

/-- Each component is the least amount of land required for a
separate use. Any remainder can be filled from either kind of asset. -/
def floors (reading : Reading) (side : Option Person) (sum : Nat) : Nat × Nat :=
  match reading, side with
  | principal, none => (0, 0)
  | principal, some _ => (sum, 0)
  | extra _, none => (sum, 0)
  | extra _, some _ => (sum, 1)

def available (sum land movable principalFloor reserveFloor : Nat) : Prop :=
  ∃ used kept, principalFloor ≤ used ∧ used ≤ sum ∧ reserveFloor ≤ kept ∧ kept ≤ 1 ∧
    used + kept ≤ land ∧ (sum - used) + (1 - kept) ≤ movable

theorem asset_test (sum land movable p q : Nat) (hp : p ≤ sum) (hq : q ≤ 1) :
    available sum land movable p q ↔
      p + q ≤ land ∧ sum + 1 ≤ land + movable := by
  constructor
  · rintro ⟨used, kept, h⟩
    omega
  · intro h
    by_cases hq' : q = 1
    · exact ⟨min sum (land-1), 1, by omega⟩
    · exact ⟨min sum land, min 1 (land-sum), by omega⟩

def passes (reading : Reading) (side : Option Person) (sum land movable : Nat) : Prop :=
  supported reading ∧ known side ∧
    available sum land movable (floors reading side sum).1 (floors reading side sum).2

theorem principal_dispute (sum land movable : Nat) :
    (passes principal none sum land movable ∧
      ¬ passes principal (some «shimon-bar-yochai») sum land movable) ↔
    sum + 1 ≤ land + movable ∧ land < sum := by
  simp [passes, supported, known, floors, asset_test, Nat.not_le]
  omega

theorem extra_dispute (sum land movable : Nat) :
    (passes (extra «rebbi-yose-b-rebbu-abun») none sum land movable ∧
      ¬ passes (extra «rebbi-yose-b-rebbu-abun») (some «shimon-bar-yochai») sum land movable) ↔
    land = sum ∧ 0 < movable := by
  simp [passes, supported, known, floors, asset_test]
  omega

theorem same_threshold (sum land movable : Nat) :
    passes principal (some «shimon-bar-yochai») sum land movable ↔
    passes (extra «rebbi-yose-b-rebbu-abun») none sum land movable := by
  simp [passes, supported, known, floors]

theorem never_both (sum land movable : Nat) :
    ¬ ((passes principal none sum land movable ∧
         ¬ passes principal (some «shimon-bar-yochai») sum land movable) ∧
       (passes (extra «rebbi-yose-b-rebbu-abun») none sum land movable ∧
         ¬ passes (extra «rebbi-yose-b-rebbu-abun») (some «shimon-bar-yochai») sum land movable)) := by
  rw [principal_dispute, extra_dispute]
  omega

theorem one_dinar_substitution (sum : Nat) (pos : 0 < sum) :
    (passes principal none sum (sum-1) 2 ∧
      ¬ passes principal (some «shimon-bar-yochai») sum (sum-1) 2) ∧
    (passes (extra «rebbi-yose-b-rebbu-abun») none sum sum 1 ∧
      ¬ passes (extra «rebbi-yose-b-rebbu-abun») (some «shimon-bar-yochai») sum sum 1) ∧
    (sum-1) + 2 = sum + 1 := by
  rw [principal_dispute, extra_dispute]
  omega

theorem all_land (sum land : Nat) (r : Reading) (hr : supported r)
    (side : Option Person) (h : known side) :
    passes r side sum land 0 ↔ sum + 1 ≤ land := by
  rcases h with rfl | rfl <;> cases r <;>
    simp [passes, hr, known, floors, asset_test] <;> omega

end Talmud.EstateSurplus
