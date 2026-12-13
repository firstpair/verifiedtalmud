import VerifiedTalmud.Catalog

/-!
# Which increases in value enter the firstborn's double portion?

SOURCE: Mishnah Bava Batra 8:4 concerns a father's estate. Bava Batra
122b–123a reads the double portion as twice an ordinary son's share.
On 123b:6 and 124a:1–2, Rabbi Yehuda HaNasi distinguishes growth that
occurs by itself from improvements made by the heirs. The latter do not
attract the extra portion.

DISPUTE: Bava Batra 124a:8. On Rav Pappa's account the Sages and Rabbi
agree about a thickening palm and soil accumulating on land. For stalks
that develop ears and buds that become dates, Rabbi looks to spontaneous
growth while the Sages point to a change of identity. The Hebrew witness
and Goldschmidt both give the arguments there without repeating the
speakers' names. We assign them by the explicit contrast in 124a:2.

MODELING: One firstborn son accepts his additional share. His n brothers
are ordinary sons. All are eligible and no other claims intervene.
Separate the original assets from the *increase* in their value. We add
nonnegative components, assume costs have been settled and divide the net
residual gain equally when the extra share does not apply. We omit debts,
waiver, disputed paternity, physical division of land and later rulings.
This is arithmetic under the two opinions, not a choice between them.
-/

namespace Talmud.Inheritance

inductive View
  | sages | rabbi
  deriving DecidableEq, Repr

def View.speaker : View → Option Person
  | .sages => none
  | .rabbi => some Catalog.«rabi»

inductive Increase
  | thickerPalm | addedSoil | earsOfGrain | ripeDates | builtHouses | plantedVines
  deriving DecidableEq, Repr

def spontaneous : Increase → Bool
  | .builtHouses | .plantedVines => false
  | _ => true

def transformed : Increase → Bool
  | .earsOfGrain | .ripeDates => true
  | _ => false

def extra (v : View) (i : Increase) : Bool :=
  spontaneous i && (v == .rabbi || !transformed i)

theorem disputed_iff (v : View) (hv : v.speaker = some Catalog.«rabi») (i : Increase) :
    extra v i ≠ extra .sages i ↔ i = .earsOfGrain ∨ i = .ripeDates := by
  cases v
  · contradiction
  · cases i <;> decide

/-- An editorial attribution of the two criteria for spontaneous increases.
A collective view has no individual speaker. -/
def reports (interpreter : Person) (speaker : Option Person) (i : Increase) : Prop :=
  interpreter = Catalog.«rav-pappa» ∧ spontaneous i = true ∧
    ∃ v : View, v.speaker = speaker ∧ extra v i = true

/-- Among spontaneous increases, a change of identity leaves only the
individually named view in favor of doubling. -/
theorem sole_supporter (p : Person) (i : Increase) :
    (reports Catalog.«rav-pappa» (some p) i ∧ ¬ reports Catalog.«rav-pappa» none i) ↔
    p = Catalog.«rabi» ∧ transformed i = true := by
  constructor
  · rintro ⟨⟨_, hs, v, hv, h⟩, hn⟩
    cases v
    · contradiction
    · have hd : extra .rabbi i ≠ extra .sages i := by
        intro e
        exact hn ⟨rfl, hs, .sages, rfl, e ▸ h⟩
      obtain rfl | rfl := (disputed_iff .rabbi rfl i).mp hd
      all_goals exact ⟨(Option.some.inj hv).symm, rfl⟩
  · rintro ⟨rfl, ht⟩
    have hs : spontaneous i = true := by cases i <;> first | rfl | contradiction
    refine ⟨⟨rfl, hs, .rabbi, rfl, by simp [extra, hs]⟩, ?_⟩
    rintro ⟨_, _, v, hv, h⟩
    cases v
    · simp [extra, ht] at h
    · contradiction

structure Estate where
  original : Nat
  unchangedGrowth : Nat
  transformedGrowth : Nat
  heirsWork : Nat

def Estate.total (e : Estate) : Nat :=
  e.original + e.unchangedGrowth + e.transformedGrowth + e.heirsWork

/-- Split the estate into amounts attracting the extra portion and amounts
shared equally. -/
structure Pools where
  doubled : Nat
  equal : Nat

def pools (v : View) (e : Estate) : Pools :=
  match v with
  | .sages => ⟨e.original + e.unchangedGrowth, e.transformedGrowth + e.heirsWork⟩
  | .rabbi => ⟨e.original + e.unchangedGrowth + e.transformedGrowth, e.heirsWork⟩

def singleGain (i : Increase) (gain : Nat) : Estate :=
  if spontaneous i then
    if transformed i then ⟨0, 0, gain, 0⟩ else ⟨0, gain, 0, 0⟩
  else ⟨0, 0, 0, gain⟩

theorem examples_agree (v : View) (i : Increase) (gain : Nat) :
    (pools v (singleGain i gain)).doubled = (if extra v i then gain else 0) ∧
    (pools v (singleGain i gain)).equal = (if extra v i then 0 else gain) := by
  cases v <;> cases i <;> simp [pools, singleGain, spontaneous, transformed, extra]

/-- There are n+1 sons. With one extra share there are n+2 shares.
Use (n+1)(n+2) ticks per unit so no fractional amounts are discarded. -/
def scale (n : Nat) := (n+1) * (n+2)

def first (n : Nat) (q : Pools) :=
  2 * (n+1) * q.doubled + (n+2) * q.equal

def brother (n : Nat) (q : Pools) :=
  (n+1) * q.doubled + (n+2) * q.equal

theorem conservation (n : Nat) (v : View) (e : Estate) :
    first n (pools v e) + n * brother n (pools v e) = scale n * e.total := by
  cases v <;> simp only [first, brother, pools, scale, Estate.total] <;> grind

theorem double_iff (n : Nat) (q : Pools) :
    first n q = 2 * brother n q ↔ q.equal = 0 := by
  have h : 2 * (n+1) * q.doubled = 2 * ((n+1) * q.doubled) := Nat.mul_assoc ..
  have he : (n+2) * q.equal = 0 ↔ q.equal = 0 := by rw [Nat.mul_eq_zero]; omega
  unfold first brother
  omega

/-- Exact redistribution in ticks, with no subtraction or rounding. -/
theorem transfer (n : Nat) (v : View) (hv : v.speaker = some Catalog.«rabi») (e : Estate) :
    first n (pools v e) = first n (pools .sages e) + n * e.transformedGrowth ∧
    brother n (pools .sages e) = brother n (pools v e) + e.transformedGrowth := by
  cases v
  · contradiction
  · simp only [first, brother, pools]
    constructor <;> grind

theorem more_iff (n : Nat) (v : View) (hv : v.speaker = some Catalog.«rabi») (e : Estate) :
    first n (pools .sages e) < first n (pools v e) ↔
      0 < n ∧ 0 < e.transformedGrowth := by
  rw [(transfer n v hv e).1, Nat.lt_add_right_iff_pos]
  have h : n * e.transformedGrowth = 0 ↔ n = 0 ∨ e.transformedGrowth = 0 := Nat.mul_eq_zero
  omega

/-- An example with two younger brothers, in ordinary units. -/
theorem mixed_estate (p : Person) :
    (∃ v : View, v.speaker = some p ∧
      first 2 (pools v ⟨120, 0, 60, 0⟩) = 90 * scale 2 ∧
      first 2 (pools .sages ⟨120, 0, 60, 0⟩) = 80 * scale 2 ∧
      brother 2 (pools v ⟨120, 0, 60, 0⟩) = 45 * scale 2 ∧
      brother 2 (pools .sages ⟨120, 0, 60, 0⟩) = 50 * scale 2) ↔ p = Catalog.«rabi» := by
  constructor
  · rintro ⟨v, hv, _⟩
    cases v
    · contradiction
    · exact (Option.some.inj hv).symm
  · rintro rfl
    exact ⟨.rabbi, by decide⟩

/-- When the whole positive estate attracts the extra share, two thirds
of the entire estate is correct only in a two-son family. -/
theorem two_thirds_iff (n : Nat) (q : Pools) (hz : q.equal = 0) (hp : 0 < q.doubled) :
    3 * first n q = 2 * (first n q + n * brother n q) ↔ n = 1 := by
  have hd := (double_iff n q).mpr hz
  have hb : 0 < brother n q := by
    simp only [brother, hz, Nat.mul_zero, Nat.add_zero]
    exact Nat.mul_pos (by omega) hp
  constructor
  · intro h
    have he : n * brother n q = 1 * brother n q := by omega
    exact Nat.mul_right_cancel hb he
  · rintro rfl
    omega

end Talmud.Inheritance
