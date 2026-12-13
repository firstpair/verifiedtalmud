import VerifiedTalmud.Catalog

namespace Talmud.BethShean
open Catalog

/- SOURCE: Jerusalem Demai 2:1:11,13. A particular garden versus a
city-wide inference. Zeira's seasonal majorities for leeks and the
separate aftergrowth question.
MODELING: Distinct gardens 0 and 1 in a hypothetical town. A permitted
purchase is granted for the argument. No claim about the reason for it.
Intervals are interiors only. Counts are hypothetical, not observed. -/

def testimony (witness buyer : Person) (permitted : Nat → Prop) :=
  witness = «joshua-b-zeruz-b-rebbi-mers-father-in-law» ∧ buyer = «rabbi-meir» ∧ permitted 0

def extension (judge : Person) (permitted : Nat → Prop) :=
  judge = rabi ∧ ∀ i, permitted i

theorem exceptionalGarden :
    ∃ p, testimony «joshua-b-zeruz-b-rebbi-mers-father-in-law» «rabbi-meir» p ∧
      ¬ extension rabi p := by
  exact ⟨fun i => i = 0, ⟨rfl, rfl, rfl⟩, fun h => absurd (h.2 1) (by decide)⟩

theorem sufficientBridge (p : Nat → Prop)
    (h : testimony «joshua-b-zeruz-b-rebbi-mers-father-in-law» «rabbi-meir» p) :
    extension rabi p ↔ ∀ i j, p i ↔ p j := by
  exact ⟨fun k i j => iff_of_true (k.2 i) (k.2 j), fun k => ⟨rfl, fun i => (k 0 i).mp h.2.2⟩⟩

inductive Season where | summer | autumn | winter deriving DecidableEq

def leekBan (reporter : Person) (s : Season) :=
  reporter = «rebbi-yose-of-kefar-dan» ∧ s ≠ .winter

def balance (speaker : Person) (s : Season) (forbidden permitted : Nat) :=
  speaker = «rav-zera» ∧ if s = .winter then forbidden < permitted else permitted < forbidden

def aftergrowth : Season → Option Bool
  | .summer => none
  | .autumn => some true
  | .winter => some false

theorem majority (s : Season) (f p : Nat) (h : balance «rav-zera» s f p) :
    (leekBan «rebbi-yose-of-kefar-dan» s ↔ f + p < 2*f) ∧ f ≠ p := by
  unfold balance at h
  unfold leekBan
  grind

theorem sameBalanceDifferentKnowledge (f p : Nat) (h : p < f) :
    balance «rav-zera» .summer f p ∧ balance «rav-zera» .autumn f p ∧
    aftergrowth .summer = none ∧ aftergrowth .autumn = some true := by
  simp [balance, aftergrowth, h]

theorem determined (s : Season) (b : Bool) (h : aftergrowth s = some b) :
    b = true ↔ leekBan «rebbi-yose-of-kefar-dan» s := by
  cases s <;> simp_all [aftergrowth, leekBan]

/- SOURCE: 2:1:13–15 compares Beth Shean and Paneas.
MODELING: Positive mentions in the two lists, restricted to five
items and to the upper district specified by Jonah for Paneas.
A missing entry is not permission. The later question about different
height plantings is left open (walnut in Hebrew, rice in English). -/

inductive Item where
  | sesame | bean | rice | walnut | leek deriving DecidableEq

def bethList (reporter : Person) (x : Item) (bundled : Prop) (s : Season) :=
  reporter = «rebbi-yose-of-kefar-dan» ∧
  (x = .sesame ∨ (x = .bean ∧ bundled) ∨ (x = .leek ∧ leekBan reporter s))

def paneasList (reporter teacher : Person) (x : Item) :=
  reporter = «rabbi-yonah» ∧ teacher = «rebbi-simeon-b-zachariah» ∧
  (x = .rice ∨ x = .walnut ∨ x = .sesame ∨ x = .bean)

theorem intersection (x : Item) (bundled : Prop) (s : Season) :
    (bethList «rebbi-yose-of-kefar-dan» x bundled s ∧
      paneasList «rabbi-yonah» «rebbi-simeon-b-zachariah» x) ↔
      x = .sesame ∨ (x = .bean ∧ bundled) := by
  cases x <;> simp [bethList, paneasList]

theorem unconditional (x : Item) :
    (∀ b s, bethList «rebbi-yose-of-kefar-dan» x b s ∧
      paneasList «rabbi-yonah» «rebbi-simeon-b-zachariah» x) ↔ x = .sesame := by
  simp only [intersection]
  constructor
  · intro h
    simpa using h False .summer
  · intro h _ _
    exact Or.inl h

-- Distinguish a majority of fields growing a kind from a majority
-- of units of that kind arriving from a restricted source.
def fieldMajority (growing other : Nat) := 2*growing > growing + other
def supplyMajority (localUnits restricted : Nat) := 2*restricted > localUnits + restricted

theorem differentDenominators (growing other localUnits : Nat)
    (h : fieldMajority growing other) (production : growing ≤ localUnits) :
    ∃ low high, low < localUnits ∧ localUnits < high ∧ ¬ supplyMajority localUnits low ∧
      supplyMajority localUnits high ∧ fieldMajority growing other := by
  refine ⟨localUnits - 1, localUnits + 1, ?_⟩
  unfold supplyMajority fieldMajority
  unfold fieldMajority at h
  omega

end Talmud.BethShean
