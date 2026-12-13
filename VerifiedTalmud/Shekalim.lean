import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Shekalim 1:4 and 2:3

The surcharge (קולבון), the amount of the contribution, and the
status of leftover coins are three distinct questions. The calculation
of a surcharge below does not include the principal.
-/

namespace Talmud.Shekalim
open Catalog

/-! ## Joint payments, Shekalim 1:4:1 -/

/-- SOURCE: for a payment for oneself and another the anonymous
opening rule counts one surcharge and Rabbi Meir counts two.
Rabbi Meir values a surcharge at one silver ma'ah, the Sages at half.
MODELING: the comparison pairs the two non-Meir rulings without
assigning a name to the anonymous one. Units are half a ma'ah.
Only ordinary liable pairs, excluding gifts, exemptions and change.
The disputed change transaction at 1:4:7 is a separate case. -/
inductive Account
  | comparison | meir

def speaker : Account → Option Person
  | .comparison => none
  | .meir => some «rabbi-meir»

def charges : Account → Nat
  | .comparison => 1
  | .meir => 2

def price : Account → Nat
  | .comparison => 1
  | .meir => 2

def fees (countRule priceRule : Account) (pairs : Nat) : Nat :=
  pairs * charges countRule * price priceRule

theorem total_ratio (r : Account) (named : speaker r = some «rabbi-meir») (pairs : Nat) :
    fees r r pairs = 4 * fees .comparison .comparison pairs := by
  cases r
  · contradiction
  · simp [fees, charges, price]
    omega

/-- The two mixed cases are counterfactual calculations, not opinions. -/
theorem isolated_changes (r : Account) (named : speaker r = some «rabbi-meir»)
    (pairs : Nat) (pos : 0 < pairs) :
    fees .comparison .comparison pairs < fees r .comparison pairs ∧
    fees r .comparison pairs = fees .comparison r pairs ∧
    fees .comparison r pairs < fees r r pairs := by
  cases r
  · contradiction
  · simp [fees, charges, price]
    omega

theorem minimum_reserve (r : Account) (named : speaker r = some «rabbi-meir»)
    (pairs budget : Nat) :
    (fees .comparison .comparison pairs ≤ budget ∧ budget < fees r r pairs) ↔
      budget / 4 < pairs ∧ pairs ≤ budget := by
  rw [total_ratio r named]
  simp [fees, charges, price]
  omega

/-! ## What counts as a fixed amount? Shekalim 2:3:1 -/

/-- DISPUTE: Rabbi Yehuda points to historical changes in coinage.
Rabbi Shimon answers that everyone gave alike at a given time.
MODELING: indices stand for periods and payers. Values code distinct
amounts or denominations, without converting historical currencies.
A schedule assigns each payer an amount in each period. The stronger
test below formalizes the historical objection, not a general ruling
attributed to Rabbi Yehuda about all possible payment schedules. -/
abbrev Schedule := Nat → Nat → Nat

def fixed (p : Person) (f : Schedule) : Prop :=
  if p = «shimon-bar-yochai» then ∀ t x y, f t x = f t y
  else p = «rabbi-yehudah-b-ilai» ∧ ∀ t u x y, f t x = f u y

theorem common_rate_iff (f : Schedule) :
    fixed «shimon-bar-yochai» f ↔ ∃ rate : Nat → Nat, ∀ t x, f t x = rate t := by
  simp only [fixed, ite_true]
  constructor
  · exact fun h => ⟨fun t => f t 0, fun t x => h t x 0⟩
  · rintro ⟨rate, h⟩ t x y
    exact (h t x).trans (h t y).symm

theorem historical_implies_current (f : Schedule) (h : fixed «rabbi-yehudah-b-ilai» f) :
    fixed «shimon-bar-yochai» f := by
  simp [fixed, show «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» by decide] at *
  exact fun t x y => h t t x y

theorem changes_across_periods (f : Schedule) (equal : fixed «shimon-bar-yochai» f)
    (payer : Nat) :
    ¬ fixed «rabbi-yehudah-b-ilai» f ↔ ∃ t u, f t payer ≠ f u payer := by
  simp only [fixed, ite_true] at equal
  simp only [fixed, ite_eq_right (show «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» by decide),
    true_and, eq_self]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro t u x y
    have same : f t payer = f u payer :=
      Classical.byContradiction (fun diff => no ⟨t, u, diff⟩)
    exact (equal t x payer).trans (same.trans (equal u payer y))
  · rintro ⟨t, u, diff⟩ all
    exact diff (all t u payer payer)

theorem changing_coin (old new : Nat) (change : old ≠ new) :
    let f : Schedule := fun t _ => if t = 0 then old else new
    fixed «shimon-bar-yochai» f ∧ ¬ fixed «rabbi-yehudah-b-ilai» f := by
  intro f
  have uniform : fixed «shimon-bar-yochai» f := by simp [fixed, f]
  exact ⟨uniform, (changes_across_periods f uniform 0).mpr ⟨0, 1, change⟩⟩

/-! ## The surplus of collected coins, Shekalim 2:3:1–2 -/

inductive House
  | shammai | hillel

inductive Purpose
  | shekel | purification

inductive Declaration
  | these | fromThese

/-- SOURCE: these cases apply to collected small change. The two
reports about other coins in 2:3:2 remain outside the model.
MODELING: return only the amount made a voluntary offering. -/
def gift (house : House) (purpose : Purpose) (words : Declaration)
    (collected cost : Nat) : Nat :=
  match house, purpose, words with
  | _, _, .fromThese | .hillel, .shekel, .these => 0
  | _, _, .these => collected - cost

theorem surplus_disagreement (purpose : Purpose) (words : Declaration)
    (collected cost : Nat) :
    gift .shammai purpose words collected cost ≠ gift .hillel purpose words collected cost ↔
      purpose = .shekel ∧ words = .these ∧ cost < collected := by
  cases purpose <;> cases words <;> simp [gift] <;> omega

/-- MODELING: test Rabbi Shimon's explanation against the Hillel
outcomes for a blanket declaration and a strictly positive surplus. -/
def explains (p : Person) (f : Schedule) (purpose : Purpose) (collected cost : Nat) : Prop :=
  fixed p f ↔ gift .hillel purpose .these collected cost = 0

theorem explanation_iff (shekel offering : Schedule) (collected cost : Nat)
    (extra : cost < collected) :
    (explains «shimon-bar-yochai» shekel .shekel collected cost ∧
     explains «shimon-bar-yochai» offering .purification collected cost) ↔
      (∃ rate : Nat → Nat, ∀ t x, shekel t x = rate t) ∧
      (∃ t x y, offering t x ≠ offering t y) := by
  have nonzero : collected - cost ≠ 0 := by omega
  simp only [explains, gift, eq_self, iff_true, nonzero, iff_false]
  rw [common_rate_iff]
  simp [fixed]

end Talmud.Shekalim
