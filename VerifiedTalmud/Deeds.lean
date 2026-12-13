import VerifiedTalmud.Catalog

namespace Talmud.Deeds
open Catalog

/- SOURCE: Jerusalem Kiddushin 1:5:5,10. Separate a monetary
threshold from physical size. The value assigned to the pearl is
a model parameter. The example itself does not specify a price. -/
def threshold (authority : Person) (unit value : Nat) :=
  (authority = «rebbi-mana-b-tanhum» ∨ authority = «rabbi-yochanan-b-napacha») ∧
  unit ≤ value

def smallLot (reporter teacher : Person) (stalks : Nat) :=
  reporter = «rebbi-mattaniah» ∧ teacher = Person.akiva ∧ stalks = 1

theorem hidden_value (stalks unit soil pearl : Nat)
    (h : smallLot «rebbi-mattaniah» Person.akiva stalks) :
    (stalks = 1 ∧ ¬ threshold «rebbi-mana-b-tanhum» unit soil ∧
      threshold «rabbi-yochanan-b-napacha» unit (soil+pearl)) ↔
    soil < unit ∧ unit - soil ≤ pearl := by
  simp [threshold,h.2]
  omega

theorem area_insufficient (unit : Nat) (h : 0 < unit) :
    ¬ ∃ predict : Nat → Prop, ∀ stalks value,
      smallLot «rebbi-mattaniah» Person.akiva stalks →
      (predict stalks ↔ threshold «rabbi-yochanan-b-napacha» unit value) := by
  rintro ⟨f,k⟩
  have a := k 1 0 ⟨rfl,rfl,rfl⟩
  have b := k 1 unit ⟨rfl,rfl,rfl⟩
  exact (Nat.not_le_of_lt h) (a.mp (b.mpr ⟨Or.inr rfl,Nat.le_refl _⟩)).2

/- 1:5:6. Limit the comparison to walking alone and a point
on the route actually traversed. A path is sold as a path. -/
def reached (authority : Option Person) (path : Bool) (walked point : Nat) :=
  0 < point ∧ point ≤ walked ∧ (path = true ∨ authority = some Person.eliezer)

theorem walking_gap (path : Bool) (walked point : Nat) :
    (reached (some Person.eliezer) path walked point ∧ ¬ reached none path walked point)
    ↔ path = false ∧ 0 < point ∧ point ≤ walked := by
  cases path <;> simp [reached] <;> grind

theorem path_agreement (walked : Nat) :
    (∀ point, reached (some Person.eliezer) true walked point ↔ reached none true walked point) ∧
    ((∀ point, reached (some Person.eliezer) false walked point ↔
      reached none false walked point) ↔ walked = 0) := by
  constructor
  · simp [reached]
  · constructor
    · intro h
      have v := h 1
      simp [reached] at v
      omega
    · intro k point
      simp [reached,k]
      omega

/- 1:5:7–8. An effective deed and payment are separate predicates.
First test delivery of a deed with payment outstanding. Next test
payment pending a planned deed. The latter opposition is conditional
on reading "disagree" as allowing immediate acquisition. -/
def throughDeed (speaker : Person) (owed paid : Bool) :=
  (speaker = «rabbi-yirmeyah» ∧ (owed = true → paid = true)) ∨ speaker = «rabbi-yonah»

def throughMoney (speaker : Person) (planned written : Bool) :=
  (speaker = «rabbi-abba» ∧ (planned = true → written = true)) ∨ speaker = «rabbi-yonah»

theorem unpaid (owed paid : Bool) :
    (throughDeed «rabbi-yonah» owed paid ∧ ¬ throughDeed «rabbi-yirmeyah» owed paid) ↔
    owed = true ∧ paid = false := by
  cases owed <;> cases paid <;> unfold throughDeed <;> decide

theorem unwritten (planned written : Bool) :
    (throughMoney «rabbi-yonah» planned written ∧ ¬ throughMoney «rabbi-abba» planned written)
    ↔ planned = true ∧ written = false := by
  cases planned <;> cases written <;> unfold throughMoney <;> decide

/-- Hypothetical transaction with both actions contemplated.
The stricter tests are applied jointly for comparison only. -/
theorem reciprocal (paid written : Bool) :
    (((written = true ∧ throughDeed «rabbi-yonah» true paid) ∨
      (paid = true ∧ throughMoney «rabbi-yonah» true written)) ∧
    ¬ ((written = true ∧ throughDeed «rabbi-yirmeyah» true paid) ∨
      (paid = true ∧ throughMoney «rabbi-abba» true written))) ↔ paid ≠ written := by
  cases paid <;> cases written <;> unfold throughDeed throughMoney <;> decide

/- 1:5:8. Yose of Mamelia interprets the two horses as combining
title protection with the scope of a gift. Test these two features,
not the validity of all hybrid documents. -/
inductive Instrument where | sale | gift | mixed
  deriving DecidableEq
open Instrument

def features (reader : Person) (kind : Instrument) (warranty whole : Bool) :=
  reader = «rebbi-yose-from-mamelia» ∧
  (warranty = true ↔ kind ≠ gift) ∧ (whole = true ↔ kind ≠ sale)

theorem combined (k : Instrument) (a b : Bool)
    (h : features «rebbi-yose-from-mamelia» k a b) :
    (a = true ∧ b = true ↔ k = mixed) ∧ (a = true ∨ b = true) := by
  rw [h.2.1,h.2.2]
  cases k <;> simp

theorem identify (x y : Instrument) (a b : Bool)
    (h : features «rebbi-yose-from-mamelia» x a b)
    (k : features «rebbi-yose-from-mamelia» y a b) : x = y := by
  have w := h.2.1.symm.trans k.2.1
  have v := h.2.2.symm.trans k.2.2
  cases x <;> cases y <;> simp_all

/- The same request to write may serve as documentation or be
a condition of the transfer. Only a posthumous deed is at issue. -/
def deathbed (speaker : Person) (writingRequired effective : Bool) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ (effective = true ↔ writingRequired = false)

theorem instruction_insufficient :
    ∀ result, ∃ required, deathbed «rabbi-yochanan-b-napacha» required result := by
  intro result
  exact ⟨!result,by cases result <;> simp [deathbed]⟩

end Talmud.Deeds
