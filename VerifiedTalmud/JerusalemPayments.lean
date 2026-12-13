import VerifiedTalmud.Catalog

/-!
# Assessing compensation and allocating the proceeds

SOURCE: Venice Jerusalem Talmud Bava Kamma 8:1:1, 8:3:1, 8:6:1.
Distinguish humiliation from the four other heads of damage. Intent
is required for humiliation. We use four cases with stated amounts in
zuz. The disputed opening case (התוקע) and its coin conversion are
outside the model. Rabbi Akiva rejects the argument from the woman's
later conduct. Her subsequent act creates no charge against herself.

DISPUTE: Under Guggenheimer's reading of 8:6:1 the listed figures are
maxima for the anonymous view and fixed for Rabbi Akiva regardless of
poverty. We model a proposed assessment no higher than the maximum,
without specifying a social ranking or a method for choosing the amount.
The general rule of intent is a necessary condition. In the listed
examples all other conditions for liability are assumed.

SOURCE: Venice Jerusalem Talmud Ketubot 6:1:1,5 (בושתה ופגמה).
The anonymous view awards the wife the whole sum. Rabbi Yehuda ben
Beteira assigns thirds depending on whether the injury is hidden or
visible. We leave the classification as an input. The text does not
number the speaker. Catalog entry I indexes the unnumbered name and
does not establish which historical namesake spoke.

MODELING: Count principal in thirds of a zuz without rounding. The wife's
share buys land and the husband enjoys its yield under the named rule.
We omit investment returns and exclude medical costs and lost earnings
from the sum allocated. The hypothetical examples combining passages
do not assign a marital status to the woman in Rabbi Akiva's case.
-/

namespace Talmud.JerusalemPayments

inductive Case
  | slap | backhand | cloakRemoved | hairUncovered
  deriving DecidableEq

def ceiling : Case → Nat
  | .slap => 200
  | _ => 400

inductive Conduct
  | deliberateOther | accidentalOther | ownAct
  deriving DecidableEq

/-- The first two coordinates are inputs to the assessment. The optional
speaker separates the anonymous scale from Rabbi Akiva's rule. -/
def award (c : Case) (act : Conduct) (speaker : Option Person) (assessment : Nat) : Nat :=
  if act = .deliberateOther then
    if speaker = some Catalog.«rabbi-akiva» then ceiling c else min (ceiling c) assessment
  else 0

theorem humiliation_iff (c : Case) (act : Conduct) (n : Nat) :
    0 < award c act (some Catalog.«rabbi-akiva») n ↔ act = .deliberateOther := by
  cases c <;> cases act <;> simp [award, ceiling]

theorem scale_gap (c : Case) (act : Conduct) (assessment : Nat) :
    award c act none assessment < award c act (some Catalog.«rabbi-akiva») assessment ↔
      act = .deliberateOther ∧ assessment < ceiling c := by
  cases act <;> simp [award] <;> omega

theorem fixed_ratio (a b : Nat) :
    award .backhand .deliberateOther (some Catalog.«rabbi-akiva») a =
      2 * award .slap .deliberateOther (some Catalog.«rabbi-akiva») b := by
  simp [award, ceiling]

/-- Account separately for the two acts in the oil-flask episode. -/
theorem later_act (original later : Nat) :
    award .hairUncovered .deliberateOther (some Catalog.«rabbi-akiva») original = 400 ∧
    award .hairUncovered .ownAct (some Catalog.«rabbi-akiva») later = 0 := by
  simp [award, ceiling]

def total (damage pain treatment wages shame : Nat) :=
  damage + pain + treatment + wages + shame

theorem other_claims_unchanged (c : Case) (n d p t w : Nat) :
    total d p t w (award c .deliberateOther (some Catalog.«rabbi-akiva») n) =
      total d p t w (award c .accidentalOther (some Catalog.«rabbi-akiva») n) + ceiling c := by
  simp [total, award]

inductive Exposure
  | hidden | visible
  deriving DecidableEq

/-- Wife's principal first, husband's immediate award second.
The argument is in zuz. The coordinates are in thirds of a zuz. -/
def split (speaker : Option Person) (x : Exposure) (amount : Nat) : Nat × Nat :=
  if speaker = some Catalog.«rabbi-yehudah-b-betera-(i)» then
    match x with
    | .hidden => (2 * amount, amount)
    | .visible => (amount, 2 * amount)
  else (3 * amount, 0)

theorem principal_conserved (p : Option Person) (x : Exposure) (amount : Nat) :
    (split p x amount).1 + (split p x amount).2 = 3 * amount := by
  unfold split
  split <;> cases x <;> simp <;> omega

theorem same_award_only_zero (x : Exposure) (n : Nat) :
    split none x n = split (some Catalog.«rabbi-yehudah-b-betera-(i)») x n ↔ n = 0 := by
  cases x <;> simp [split] <;> omega

theorem exchange (n : Nat) :
    split (some Catalog.«rabbi-yehudah-b-betera-(i)») .visible n =
      (split (some Catalog.«rabbi-yehudah-b-betera-(i)») .hidden n).swap := by
  simp [split, Prod.swap]

/-- Pool two independent monetary awards after classifying each. -/
def pooled (p : Person) (hidden visible : Nat) : Nat × Nat :=
  let a := split (some p) .hidden hidden
  let b := split (some p) .visible visible
  (a.1 + b.1, a.2 + b.2)

theorem larger_share_iff (h v : Nat) :
    let s := pooled Catalog.«rabbi-yehudah-b-betera-(i)» h v
    (s.2 < s.1 ↔ v < h) ∧ (s.1 = s.2 ↔ h = v) := by
  simp [pooled, split]
  omega

theorem reconstruct (h v h' v' : Nat) :
    pooled Catalog.«rabbi-yehudah-b-betera-(i)» h v =
      pooled Catalog.«rabbi-yehudah-b-betera-(i)» h' v' ↔ h = h' ∧ v = v' := by
  simp [pooled, split]
  omega

theorem whole_zuz_iff (h v : Nat) :
    let s := pooled Catalog.«rabbi-yehudah-b-betera-(i)» h v
    (s.1 % 3 = 0 ∧ s.2 % 3 = 0) ↔ h % 3 = v % 3 := by
  simp [pooled, split]
  omega

theorem hypothetical_payment (n : Nat) :
    let payment := award .hairUncovered .deliberateOther (some Catalog.«rabbi-akiva») n
    let s := split (some Catalog.«rabbi-yehudah-b-betera-(i)») .visible payment
    s = (400, 800) ∧ s.1 / 3 + s.2 / 3 + 1 = payment := by
  simp [split, award, ceiling]

end Talmud.JerusalemPayments
