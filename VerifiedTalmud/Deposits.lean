import VerifiedTalmud.Catalog

/-!
# Unequal deposits claimed by both parties

SOURCE: Mishnah Bava Metzia 3:4–5. Two people deposit 100 and 200 zuz
with one custodian. Each claims the larger amount. A parallel case concerns
vessels worth 100 and 1,000 zuz. The question is what can be released now.

DISPUTE: The anonymous ruling releases the smaller value to each claimant,
holding the difference until Elijah comes. For the vessels, one receives the
smaller vessel and the other its value from the larger one. Rabbi Yose asks
what the dishonest claimant would lose and would hold everything instead.

WITNESSES: Bavli Bava Metzia 37a (Goldschmidt) and Yerushalmi Bava Metzia
3:3:1 (Schwab) give the objection in both cases. In the Venice text at
Yerushalmi 3:3:1 the objection occurs once after the pair of cases. We
follow the separate Mishnah text. The attribution of the unqualified name
רבי יוסי follows Sefaria's topic rabbi-yose-b-chalafta.

MODELING: One claimant owns each deposit, but the custodian cannot tell
which. We assume the two rules apply and abstract from the circumstances
of custody discussed on 37a. Account in whole units of value with no costs
or losses in realizing value. The model omits the means of dividing a vessel,
later resolution, and behavioral claims about deterring fraud. Arbitrary
ordered amounts, including zero and equality, extend the two examples.
-/

namespace Talmud.BavaMetzia.Deposits

inductive Rule
  | releaseMinimum
  | holdAll
  deriving DecidableEq, Repr

def Rule.speaker : Rule → Option Person
  | .releaseMinimum => none
  | .holdAll => some Catalog.«rabbi-yose-b-chalafta»

/-- Equal value for each claimant, plus the total retained by the custodian. -/
structure Allocation where
  each : Nat
  held : Nat
  deriving DecidableEq, Repr

def allocate : Rule → Nat → Nat → Allocation
  | .releaseMinimum, low, high => ⟨low, high - low⟩
  | .holdAll, low, high => ⟨0, low + high⟩

/-- Neither claimant receives more than their deposit under either possible
assignment of the deposits. The proposed payouts need not be equal. -/
def Safe (low high x y : Nat) : Prop :=
  (x ≤ low ∧ y ≤ high) ∧ (x ≤ high ∧ y ≤ low)

theorem conservation (r : Rule) (low high : Nat) (h : low ≤ high) :
    2 * (allocate r low high).each + (allocate r low high).held = low + high := by
  cases r <;> simp only [allocate] <;> omega

/-- The anonymous rule achieves the greatest possible safe payment to each
claimant simultaneously. -/
theorem safe_iff (low high x y : Nat) (h : low ≤ high) :
    Safe low high x y ↔
      x ≤ (allocate .releaseMinimum low high).each ∧
      y ≤ (allocate .releaseMinimum low high).each := by
  simp only [Safe, allocate]
  omega

/-- Even allowing unequal payments, releasing the maximum safe total forces
the unique pair of payments in the anonymous ruling. -/
theorem unique_maximum (low high x y : Nat) (h : low ≤ high) (hs : Safe low high x y) :
    x + y ≤ 2 * low ∧ (x + y = 2 * low ↔ x = low ∧ y = low) := by
  have := (safe_iff low high x y h).mp hs
  simp only [allocate] at this
  omega

/-- The named dissenter withholds even the smaller depositor's own funds.
Only the immediate shortfall is modeled. -/
theorem named_withholding (p : Person) (r : Rule) (hs : r.speaker = some p)
    (low high : Nat) (h : 0 < low) :
    p = Catalog.«rabbi-yose-b-chalafta» ∧
    (allocate r low high).each < low ∧ (allocate r low high).held = low + high := by
  cases r with
  | releaseMinimum => contradiction
  | holdAll =>
    simp only [Rule.speaker, Option.some.injEq] at hs
    exact ⟨hs.symm, h, rfl⟩

theorem additional_reserve (low high : Nat) (h : low ≤ high) :
    (allocate .holdAll low high).held =
      (allocate .releaseMinimum low high).held + 2 * low := by
  simp only [allocate]
  omega

/-- At zero the two arithmetic extensions coincide. -/
theorem agree_iff_zero (low high : Nat) :
    allocate .releaseMinimum low high = allocate .holdAll low high ↔ low = 0 := by
  constructor
  · intro h
    exact congrArg Allocation.each h
  · rintro rfl
    simp [allocate]

theorem money_case :
    allocate .releaseMinimum 100 200 = ⟨100, 100⟩ ∧
    allocate .holdAll 100 200 = ⟨0, 300⟩ := by decide

theorem vessel_case :
    allocate .releaseMinimum 100 1000 = ⟨100, 900⟩ ∧
    allocate .holdAll 100 1000 = ⟨0, 1100⟩ := by decide

end Talmud.BavaMetzia.Deposits
