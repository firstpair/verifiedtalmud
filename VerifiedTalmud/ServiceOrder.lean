import VerifiedTalmud.Catalog

/-!
# Zevachim 90b:12 and 91a:6–9. Consumption and a rejected inference

Only three classes of portions still eligible for consumption are in
view. The Hebrew expressly mentions the sin offering in the Sages'
response. We use it as the representative of today's higher class,
leaving the internal order of that class outside the model.
-/

namespace Talmud.ServiceOrder
open Catalog

inductive Portion where
  | earlierPeace | currentPeace | currentSin
  deriving DecidableEq

open Portion

/-- None denotes the unnamed Sages. For equal dates we use the
inference made on 91a:6. Smaller numbers indicate earlier positions. -/
def rank (speaker : Option Person) : Portion → Nat
  | earlierPeace => if speaker = some Person.meir then 0 else 1
  | currentSin => if speaker = some Person.meir then 1 else 0
  | currentPeace => 2

def precedes (speaker : Option Person) (a b : Portion) : Prop :=
  rank speaker a < rank speaker b

theorem disputed_pair (a b : Portion) :
    (precedes (some Person.meir) a b ∧ ¬ precedes none a b) ↔
      a = earlierPeace ∧ b = currentSin := by
  cases a <;> cases b <;> unfold precedes <;> decide

theorem shared_order (a b : Portion) :
    (precedes (some Person.meir) a b ∧ precedes none a b) ↔
      a ≠ currentPeace ∧ b = currentPeace := by
  cases a <;> cases b <;> unfold precedes <;> decide

/-- A common schedule must honor each strict priority of both views
for portions present at the meal. -/
def respects (speaker : Option Person) (present : Portion → Prop)
    (slot : Portion → Nat) : Prop :=
  ∀ a b, present a → present b → precedes speaker a b → slot a < slot b

theorem common_schedule (present : Portion → Prop) :
    (∃ slot, respects (some Person.meir) present slot ∧ respects none present slot) ↔
    ¬ (present earlierPeace ∧ present currentSin) := by
  constructor
  · rintro ⟨slot,m,s⟩ ⟨a,b⟩
    have h := m _ _ a b (by unfold precedes; decide)
    have k := s _ _ b a (by unfold precedes; decide)
    omega
  · intro h
    refine ⟨rank none, ?_, fun _ _ _ _ hp => hp⟩
    intro a b ha hb hm
    apply Classical.byContradiction
    intro no
    obtain ⟨rfl,rfl⟩ := (disputed_pair a b).1 ⟨hm,no⟩
    exact h ⟨ha,hb⟩

/-! Rava distinguishes an observed count from a prescribed frequency.
The numerical comparison below is a model of the attempted inference.
It does not choose which priority wins or quantify the exceptional
comparison discussed in 91a:8–9. -/

def relevant (speaker : Person) (prescribed : Bool) (common other : Nat) : Prop :=
  speaker = rava ∧ prescribed = true ∧ other < common

theorem no_count_suffices (other bound : Nat) :
    ∃ common, bound < common ∧ other < common ∧ ¬ relevant rava false common other := by
  refine ⟨other + bound + 1, by omega, by omega, ?_⟩
  simp [relevant]

inductive Priority where
  | frequency | sanctity
  deriving DecidableEq

/-- Two candidate resolutions of the open question. Both give precedence
to greater sanctity when the competing item is merely common. -/
def higherFirst (speaker : Person) (p : Priority) (prescribed : Bool)
    (common other : Nat) : Prop :=
  ¬ relevant speaker prescribed common other ∨ p = .sanctity

theorem distinguishes (prescribed : Bool) (common other : Nat) :
    (higherFirst rava .sanctity prescribed common other ∧
      ¬ higherFirst rava .frequency prescribed common other) ↔
    prescribed = true ∧ other < common := by
  simp [higherFirst, relevant]

theorem same_day_inconclusive (a b : Nat) (p : Priority) :
    precedes (some Person.meir) currentSin currentPeace ∧ higherFirst rava p false a b := by
  exact ⟨by unfold precedes; decide, .inl (by simp [relevant])⟩

end Talmud.ServiceOrder
