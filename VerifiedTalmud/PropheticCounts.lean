import VerifiedTalmud.Catalog

/-!
# Makkot 23b:18–24a:27

SOURCE: the order is that of the exposition, not a chronology.
MODELING: count the principles in each formulation. The original
commandments remain the subject of the exposition throughout.
-/

namespace Talmud.PropheticCounts
open Catalog
set_option autoImplicit false

inductive Verse where
  | psalm15 | isaiah33 | micah6 | isaiah56 | amos5 | habakkuk2
  deriving DecidableEq

open Verse

def speaker : Verse → Person
  | psalm15 => «king-david»
  | isaiah33 | isaiah56 => «isaiah»
  | micah6 => «micah»
  | amos5 => «amos»
  | habakkuk2 => «habakkuk»

def proposed : Verse → Nat
  | psalm15 => 11
  | isaiah33 => 6
  | micah6 => 3
  | isaiah56 => 2
  | amos5 | habakkuk2 => 1

/-- SOURCE: Rabbi Simlai's initial tally and the proposed summaries.
No assertion that a summary repeals any of the original duties. -/
def exposition (teacher recipient author : Person) (verse : Verse)
    (duties principles : Nat) : Prop :=
  teacher = «rabbi-simlai» ∧ recipient = «moses» ∧ speaker verse = author ∧
  duties = 365 + 248 ∧ principles = proposed verse

theorem fewer_principles_same_total (p q : Person) (v w : Verse) (x y a b : Nat)
    (h : exposition «rabbi-simlai» «moses» p v x a)
    (k : exposition «rabbi-simlai» «moses» q w y b) (less : b < a) :
    x = y ∧ y = 613 ∧ a < x ∧ b < y := by
  obtain ⟨_, _, _, rfl, rfl⟩ := h
  obtain ⟨_, _, _, rfl, _⟩ := k
  cases v <;> simp [proposed] at * <;> omega

/-- The two passages from Isaiah straddle the Micah count.
The speaker cannot be the sole key to a numerical index. -/
theorem isaiah_straddles_micah :
    (∃ v w, speaker v = «isaiah» ∧ speaker w = «isaiah» ∧
      speaker micah6 = «micah» ∧ proposed w < proposed micah6 ∧
      proposed micah6 < proposed v) ∧
    ¬ ∃ count : Person → Nat, ∀ v, count (speaker v) = proposed v := by
  refine ⟨⟨isaiah33, isaiah56, by decide⟩, ?_⟩
  rintro ⟨count, h⟩
  have x : count «isaiah» = 6 := h isaiah33
  have y : count «isaiah» = 2 := h isaiah56
  omega

/-- DISPUTE: 24a:15–16. Compare readings of the promise in Psalm 15
on a count of distinct practices performed, bounded by the list size. -/
def promise (author : Person) (reader : Option Person) (done : Nat) : Prop :=
  author = speaker psalm15 ∧ done ≤ proposed psalm15 ∧
    ((reader = some «rabban-gamliel» ∧ done = proposed psalm15) ∨
      (reader = none ∧ 0 < done))

theorem promise_gap (done : Nat) :
    (promise «king-david» none done ∧
     ¬ promise «king-david» (some «rabban-gamliel») done) ↔
    1 ≤ done ∧ done ≤ 10 := by
  simp [promise, proposed, speaker]
  omega

/-- MODELING: an arbitrary pattern of performance. Even if a shorter
list were a literal initial segment, fulfilling it need not fulfill
the longer list. No such inclusion is assumed about these verses. -/
def allMet (n : Nat) (performed : Nat → Prop) : Prop :=
  ∀ i, i < n → performed i

private theorem inclusion_iff (a b : Nat) :
    (∀ f, allMet a f → allMet b f) ↔ b ≤ a := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hba
    have bad := h (fun i => i < a) (fun _ hi => hi) a (by omega)
    exact Nat.lt_irrefl _ bad
  · exact fun h _ ha i hi => ha i (Nat.lt_of_lt_of_le hi h)

theorem smaller_count_no_entailment (v w : Verse) (p q : Person) (n a b : Nat)
    (x : exposition «rabbi-simlai» «moses» p v n a)
    (y : exposition «rabbi-simlai» «moses» q w n b) (less : b < a) :
    (∀ f, allMet (proposed v) f → allMet (proposed w) f) ∧
    ¬ (∀ f, allMet (proposed w) f → allMet (proposed v) f) := by
  rw [inclusion_iff, inclusion_iff, ← x.2.2.2.2, ← y.2.2.2.2]
  omega

/-- DISPUTE: 24a:27. 'none' is the whole-Torah reading of "Seek Me".
It makes no new numerical claim. Only alternatives raised here count. -/
def reading (critic author : Person) (v : Verse) (r : Option Nat) : Prop :=
  critic = «rav-nahman-b-yitzhak» ∧ author = speaker v ∧
    (r = some (proposed v) ∨ (v = amos5 ∧ r = none))

def settles (critic author : Person) (v : Verse) (n : Nat) : Prop :=
  reading critic author v (some n) ∧ ∀ r, reading critic author v r → r = some n

theorem amos_open :
    reading «rav-nahman-b-yitzhak» «amos» amos5 (some 1) ∧
    reading «rav-nahman-b-yitzhak» «amos» amos5 none ∧
    ¬ ∃ n, settles «rav-nahman-b-yitzhak» «amos» amos5 n := by
  have alt : reading «rav-nahman-b-yitzhak» «amos» amos5 none :=
    ⟨rfl, rfl, Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨⟨rfl, rfl, Or.inl rfl⟩, alt, fun ⟨_, h⟩ => by cases h.2 _ alt⟩

theorem unchallenged_singleton (p : Person) (v : Verse) :
    settles «rav-nahman-b-yitzhak» p v 1 ↔ p = «habakkuk» ∧ v = habakkuk2 := by
  cases v <;> simp [settles, reading, speaker, proposed]

theorem counts_cannot_resolve_objection :
    proposed amos5 = proposed habakkuk2 ∧
    ¬ ∃ test : Nat → Prop,
      (test (proposed amos5) ↔ settles «rav-nahman-b-yitzhak» «amos» amos5 1) ∧
      (test (proposed habakkuk2) ↔ settles «rav-nahman-b-yitzhak» «habakkuk» habakkuk2 1) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨test, hA, hH⟩
  have h := (unchallenged_singleton «habakkuk» habakkuk2).mpr ⟨rfl, rfl⟩
  exact amos_open.2.2 ⟨1, hA.mp (hH.mpr h)⟩

end Talmud.PropheticCounts
