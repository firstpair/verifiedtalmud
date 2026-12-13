import VerifiedTalmud.Catalog

/-!
Bava Batra 15a:3–8. A principal writer need not write the conclusion.
The discussion of the Torah deliberately offers two different accounts.
Only the proposed division of labor for other books is modeled by
retrospective notices. No claim about historical authorship is proved.
-/
namespace Talmud.Completion
open Catalog

inductive Ending | successor | tears deriving DecidableEq
open Ending

def reports (speaker : Person) (e : Ending) : Prop :=
  match e with
  | successor => speaker = Person.yehuda ∨ speaker = «rabbi-nehemiyah»
  | tears => speaker = «shimon-bar-yochai»

/-- Verse numbers within the last chapter, not offsets from the end. -/
def hand (e : Ending) (verse : Nat) : Person :=
  if e = successor ∧ 5 ≤ verse then joshua else moses

def writtenInTears (e : Ending) (verse : Nat) := e = tears ∧ 5 ≤ verse

def exceptional (e : Ending) (verse : Nat) :=
  hand e verse ≠ moses ∨ writtenInTears e verse

theorem difference (verse : Nat) (lo : 1 ≤ verse) (hi : verse ≤ 12) :
    hand successor verse ≠ hand tears verse ↔ verse ∈ [5,6,7,8,9,10,11,12] := by
  simp [hand]
  simp [show joshua ≠ moses by decide] <;> omega

theorem two_reports (p : Person) (hp : p = Person.yehuda ∨ p = «rabbi-nehemiyah»)
    (e : Ending) (h : reports p e) (i : Nat) (hi : 5 ≤ i) :
    hand e i = joshua := by
  cases e
  · simp [hand,hi]
  · exfalso
    change p = «shimon-bar-yochai» at h
    rcases hp with rfl | rfl <;> revert h <;> decide

theorem shimon (e : Ending) (h : reports «shimon-bar-yochai» e) (i : Nat) (hi : 5 ≤ i) :
    hand e i = moses ∧ writtenInTears e i := by
  cases e
  · exfalso
    unfold reports at h
    revert h
    decide
  · simp [hand,writtenInTears,hi]

theorem same_boundary (e : Ending) (verse : Nat) :
    exceptional e verse ↔ 5 ≤ verse := by
  cases e <;> simp [exceptional,hand,writtenInTears]
  simp [show joshua ≠ moses by decide]

/-- Reading by one person is represented by equal consecutive reader
    assignments within the exceptional block. No restrictions outside it. -/
def reading (p : Person) (e : Ending) (reader : Nat → Person) :=
  p = rav ∧ ∀ i, i < 12 → exceptional e i → reader (i+1) = reader i

theorem one_reader (e : Ending) (r : Nat → Person) :
    reading rav e r ↔ ∀ i, 5 ≤ i → i ≤ 12 → r i = r 5 := by
  simp only [reading,true_and,same_boundary]
  constructor
  · intro h i start stop
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i+1 = 5
      · exact congrArg r he
      · exact (h i (by omega) (by omega)).trans (ih (by omega) (by omega))
  · intro h i bound start
    exact (h (i+1) (by omega) bound).trans (h i start (by omega)).symm

theorem reading_cannot_select (r : Nat → Person) :
    reading rav successor r ↔ reading rav tears r := by
  rw [one_reader,one_reader]

theorem no_unique_writer (r : Nat → Person) (ok : reading rav successor r) :
    (∃ e, reading rav e r ∧ hand e 12 = moses) ∧
    (∃ e, reading rav e r ∧ hand e 12 = joshua) :=
  ⟨⟨tears, (reading_cannot_select r).mp ok, rfl⟩, ⟨successor, ok, rfl⟩⟩

/- A retrospective notice is composed after the subject's lifetime and
   no later than the writer’s final moment. Test the upper bound alone,
   without birth dates. The strict order models events, not years. -/
abbrev EndTime := Person → Nat

def canRecord (d : EndTime) (subject writer : Person) :=
  ∃ t, d subject < t ∧ t ≤ d writer

theorem lifetime_test (d : EndTime) (p q : Person) :
    canRecord d p q ↔ d p < d q := by
  exact ⟨fun ⟨_,a,b⟩ => Nat.lt_of_lt_of_le a b, fun h => ⟨_,h,Nat.le_refl _⟩⟩

theorem joshua_chain (d : EndTime)
    (a : canRecord d joshua elazar) (b : canRecord d elazar pinchas) :
    canRecord d joshua pinchas ∧ ¬ canRecord d elazar joshua := by
  simp only [lifetime_test] at *
  omega

theorem final_notice (d : EndTime) (p : Person) (hp : p ∈ [joshua,elazar,pinchas])
    (a : canRecord d joshua elazar) (b : canRecord d elazar pinchas) :
    canRecord d elazar p ↔ p = pinchas := by
  simp only [lifetime_test] at *
  simp at hp
  rcases hp with rfl | rfl | rfl <;> simp [show joshua ≠ pinchas by decide,
    show elazar ≠ pinchas by decide] <;> omega

theorem no_order_for_finishers (older younger : Person) (hne : older ≠ younger)
    (a : older ≠ «samuel-(prophet)») (b : younger ≠ «samuel-(prophet)») :
    ∃ d : EndTime, canRecord d «samuel-(prophet)» older ∧
      canRecord d «samuel-(prophet)» younger ∧ d older < d younger := by
  refine ⟨fun p => if p = «samuel-(prophet)» then 0 else if p = older then 1 else 2, ?_⟩
  simp [lifetime_test,a,b,Ne.symm hne]

theorem gad_natan :
    ∀ p q, (p = «gad-the-seer» ∧ q = natan ∨ p = natan ∧ q = «gad-the-seer») →
    ∃ d : EndTime, canRecord d «samuel-(prophet)» p ∧
      canRecord d «samuel-(prophet)» q ∧ d p < d q := by
  rintro p q (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    exact no_order_for_finishers _ _ (by decide) (by decide) (by decide)
/- 15a:2–3. Model only the genealogy discussed there, with Ezra's
   own entry at k. The follow-on generations have larger indices. -/
def chronicler (k i : Nat) : Person := if i ≤ k then ezra else nehemiah

theorem boundary_of_genealogy (k i : Nat) :
    (chronicler k i = ezra ∧ chronicler k (i+1) = nehemiah) ↔ i = k := by
  by_cases h : i ≤ k <;> by_cases q : i+1 ≤ k <;>
    simp [chronicler,h,q,show ezra ≠ nehemiah by decide,show nehemiah ≠ ezra by decide] <;> omega

theorem genealogy_order (k i j : Nat)
    (e : chronicler k i = ezra) (n : chronicler k j = nehemiah) : i < j := by
  unfold chronicler at *
  split at e <;> split at n <;> first | omega | contradiction | revert e n; decide

theorem recover_cut (k n : Nat) (h : ∀ i, chronicler k i = chronicler n i) : k = n := by
  have e := (boundary_of_genealogy k k).mpr rfl
  rw [h,h] at e
  exact (boundary_of_genealogy n k).mp e
end Talmud.Completion
