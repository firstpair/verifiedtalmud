import VerifiedTalmud.Catalog

/-!
# Consecrated money and competing valuations

Meilah 21b and Temurah 27b. Each section isolates one question from
its passage. These reports do not imply a general rule about liability
or a practical valuation policy.
-/

namespace Talmud.Consecration
open Catalog

/-! ## Spending from a purse, Meilah 21b:9–12

MODELING: A nonempty purse of equal perutot. Exactly one is consecrated
in the mixed case. Order coins by their eventual spending positions,
numbered 1 through n. No probabilities are assigned. The alignment of
thresholds with possible and certain use does not ascribe an argument
about probability to either party.
-/

def position (n i : Nat) : Prop := 1 ≤ i ∧ i ≤ n

def possible (n spent : Nat) : Prop :=
  ∃ i, position n i ∧ i ≤ spent

def certain (n spent : Nat) : Prop :=
  ∀ i, position n i → i ≤ spent

theorem possible_iff (n spent : Nat) (hn : 0 < n) :
    possible n spent ↔ 0 < spent := by
  constructor
  · rintro ⟨i,⟨lo,_⟩,hi⟩
    omega
  · intro h
    exact ⟨1,⟨by decide, hn⟩,h⟩

theorem certain_iff (n spent : Nat) (hn : 0 < n) :
    certain n spent ↔ n ≤ spent := by
  constructor
  · exact fun h => h n ⟨hn, Nat.le_refl n⟩
  · rintro h i ⟨_,hi⟩
    omega

/-- None stands for the unnamed Sages. The second formulation reserves
a coin before the purse can be exhausted. -/
def liable (speaker : Option Person) (reserved : Bool) (n spent : Nat) : Prop :=
  if speaker = some Person.akiva ∧ reserved = false then 1 ≤ spent else n ≤ spent

theorem mixed_thresholds (n spent : Nat) (hn : 0 < n) :
    (liable (some Person.akiva) false n spent ↔ possible n spent) ∧
    (liable none false n spent ↔ certain n spent) := by
  simp [liable, possible_iff n spent hn, certain_iff n spent hn]
  <;> omega

theorem mixed_difference (n spent : Nat) :
    (liable (some Person.akiva) false n spent ∧ ¬ liable none false n spent) ↔
    0 < spent ∧ spent < n := by
  simp [liable]
  <;> omega

theorem two_possible_histories (n spent : Nat)
    (ha : liable (some Person.akiva) false n spent) (hs : ¬ liable none false n spent) :
    ∃ i j, position n i ∧ position n j ∧ i ≤ spent ∧ spent < j := by
  obtain ⟨lo,hi⟩ := (mixed_difference n spent).1 ⟨ha,hs⟩
  exact ⟨1, n, ⟨by decide,by omega⟩, ⟨by omega, by omega⟩, lo, hi⟩

theorem disagreement_possible (n : Nat) :
    (∃ spent, spent ≤ n ∧ liable (some Person.akiva) false n spent ∧
      ¬ liable none false n spent) ↔ 2 ≤ n := by
  simp only [mixed_difference]
  constructor
  · rintro ⟨s,le,lo,hi⟩
    omega
  · intro h
    exact ⟨1,by omega,by omega,by omega⟩

def reading (interpreter : Person) (reserved : Bool) : Prop :=
  interpreter = «rabbi-yochanan-b-napacha» ∧ reserved = true

theorem reservation (r : Bool) (n spent : Nat) (hs : spent ≤ n)
    (h : reading «rabbi-yochanan-b-napacha» r) :
    (liable (some Person.akiva) r n spent ↔ liable none r n spent) ∧
    (liable none r n spent ↔ spent = n) := by
  simp [liable, h.2]
  omega

/-! ## Deposits, Meilah 21b:8. Assume the deposit was spent.
Only the recipient's status is modeled. -/

inductive Recipient where
  | householder | changer | shopkeeper
  deriving DecidableEq

def useAllowed (speaker : Person) (r : Recipient) (bound : Bool) : Prop :=
  bound = false ∧ (r = .changer ∨ (r = .shopkeeper ∧ speaker = Person.yehuda))

theorem deposit_dispute (r : Recipient) (bound : Bool) :
    (¬ useAllowed Person.meir r bound ∧ useAllowed Person.yehuda r bound) ↔
      r = .shopkeeper ∧ bound = false := by
  cases r <;> cases bound <;> unfold useAllowed <;> decide

theorem bound_deposit (r : Recipient) :
    ¬ useAllowed Person.meir r true ∧ ¬ useAllowed Person.yehuda r true := by
  simp [useAllowed]

/-! ## A maneh redeemed for a peruta, Temurah 27b:6–7

One resolution in the Gemara distinguishes the effect of the completed
act from prior permission. The alternative explanation on 27b:8–9 is
not combined with this one.
-/

inductive Issue where
  | permission | effect
  deriving DecidableEq

def accepts (interpreter authority : Person) (question : Issue) : Prop :=
  authority = «shmuel-(amora)» ∧
    (interpreter = «rabbi-yirmeyah» ∨ (interpreter = «rabbi-yonah» ∧ question = .effect))

theorem redemption_dispute (q : Issue) :
    (accepts «rabbi-yirmeyah» «shmuel-(amora)» q ∧
     ¬ accepts «rabbi-yonah» «shmuel-(amora)» q) ↔ q = .permission := by
  cases q <;> unfold accepts <;> decide

theorem effect_without_permission :
    accepts «rabbi-yonah» «shmuel-(amora)» .effect ∧
    ¬ accepts «rabbi-yonah» «shmuel-(amora)» .permission := by
  unfold accepts
  decide

/-! ## Appraisals, Temurah 27b:10–13

SOURCE: Ulla distinguishes an initial pair of appraisers from three.
Rav Safra's numerical comparison is invoked as an objection. The reply
limits its application here on account of the rabbinic valuation rule.
MODELING: The first valuation has been paid. Compare two unanimous
panels and the extra payment implied by choosing the higher second
valuation. A tie under the strict majority test yields no majority
argument. The separate treasury-favoring objection is left distinct.
-/

inductive Initial where
  | two | three
  deriving DecidableEq

def panelSize : Initial → Nat
  | .two => 2
  | .three => 3

def additional (speaker : Person) (initial : Initial) (later paid revised : Nat) : Nat :=
  if (speaker = ulla ∧ initial = .two ∧ 3 ≤ later) ∨
     (speaker = «rav-safra» ∧ panelSize initial < later)
  then revised - paid else 0

theorem initial_pair (later paid revised : Nat) (h : 3 ≤ later) :
    additional ulla .two later paid revised = revised - paid ∧
    additional «rav-safra» .two later paid revised = revised - paid := by
  simp [additional, panelSize, h, show 2 < later by omega]

theorem difference_exact (i : Initial) (later paid revised : Nat) :
    additional ulla i later paid revised ≠ additional «rav-safra» i later paid revised ↔
      i = .three ∧ 3 < later ∧ paid < revised := by
  have ne : ulla ≠ «rav-safra» := by decide
  cases i <;> simp [additional, ne, Ne.symm ne, panelSize] <;> grind

theorem hundred (paid revised : Nat) (h : paid < revised) :
    additional ulla .three 100 paid revised = 0 ∧
    paid + additional «rav-safra» .three 100 paid revised = revised := by
  have ne : ulla ≠ «rav-safra» := by decide
  simp [additional, panelSize, ne]
  omega

theorem equal_panels (paid revised : Nat) (h : paid < revised) :
    additional ulla .three 3 paid revised = 0 ∧
    additional «rav-safra» .three 3 paid revised = 0 ∧
    0 < revised - paid := by
  have ne : «rav-safra» ≠ ulla := by decide
  simp [additional, panelSize, ne, Ne.symm ne]
  omega

theorem pair_total (later paid revised : Nat) (h : 3 ≤ later) :
    paid + additional ulla .two later paid revised = max paid revised := by
  rw [(initial_pair later paid revised h).1]
  omega

end Talmud.Consecration
