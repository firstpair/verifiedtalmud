import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Peah 6:5–6

SOURCE: the Jerusalem witness. Keep the two-seah size test separate
from protection by nearby standing grain. Assume all other conditions
for the law of forgotten produce. The proofs concern these tests alone.
-/

namespace Talmud.Sheaves
open Catalog

/-! ## One large sheaf or two bundles, Peah 6:5:1 and 6:6:6 -/

inductive Measure
  | together | individually

def authority : Measure → Option Person
  | .together => some «rabban-gamliel»
  | .individually => none  -- the Sages

/-- DISPUTE: Rabban Gamliel carries the result for one sheaf over to
two. The Sages distinguish a sheaf like a stack from two bundles.
MODELING: s is the number of volume units in a seah. A zero in
either slot means that there is only one sheaf. Restrict the claims
to the stated total of two seah, with one or two sheaves. -/
def ownerKeeps (m : Measure) (s x y : Nat) : Prop :=
  match m with
  | .together => 2 * s ≤ x + y
  | .individually => 2 * s ≤ x ∨ 2 * s ≤ y

theorem division_iff (m : Measure) (named : authority m = some «rabban-gamliel»)
    (s x y : Nat) (total : x + y = 2 * s) :
    (ownerKeeps m s x y ∧ ¬ ownerKeeps .individually s x y) ↔
      0 < x ∧ 0 < y := by
  cases m
  · simp [ownerKeeps]
    omega
  · contradiction

/-- A test depending only on total volume cannot distinguish a single
stack-like sheaf from two smaller ones with exactly that total. -/
theorem volume_alone_iff (m : Measure) (s : Nat) (hs : 0 < s) :
    (∃ test : Nat → Prop, ∀ x y : Nat, x + y = 2 * s →
      (ownerKeeps m s x y ↔ test (x + y))) ↔
    authority m = some «rabban-gamliel» := by
  cases m
  · exact iff_of_true ⟨fun n => 2 * s ≤ n, fun _ _ _ => Iff.rfl⟩ rfl
  · constructor
    · rintro ⟨test, fits⟩
      have one := (fits (2 * s) 0 (by omega)).mp (Or.inl (Nat.le_refl _))
      have pair := fits s s (by omega)
      rw [show s + s = 2 * s + 0 by omega] at pair
      have yes := pair.mpr one
      simp [ownerKeeps] at yes
      omega
    · intro h
      contradiction

/-- SOURCE: הא אם היו שתיהן עקורות לבעל הבית. The Gemara identifies
the reading of the two cut portions by the outcome in that case. -/
theorem both_cut_identify (m : Measure) (s : Nat) (hs : 0 < s) :
    ownerKeeps m s s s ↔ authority m = some «rabban-gamliel» := by
  cases m <;> simp [ownerKeeps, authority] <;> omega

/-! ## One seah cut and one standing, Peah 6:6:1,8 -/

inductive Right
  | absent | possibleOnly | realized

inductive Reading
  | actualOnly | potential

/-- SOURCE: Rabbi Yose combines the two portions unless an intervening
right of the poor separates them. The Gemara's question asks whether
eligibility alone suffices. Its answer includes eligibility. The first
reading below is a hypothesis, not an additional named ruling. -/
def combine (speaker : Option Person) (r : Reading) (i : Right) : Prop :=
  speaker = some «rabbi-yose-b-chalafta» ∧
    (i = .absent ∨ (r = .actualOnly ∧ i = .possibleOnly))

theorem eligibility_difference (i : Right) :
    (combine (some «rabbi-yose-b-chalafta») .actualOnly i ∧
      ¬ combine (some «rabbi-yose-b-chalafta») .potential i) ↔
    i = .possibleOnly := by
  cases i <;> simp [combine]

/-- MODELING: use the two-seah size test for the two one-seah
portions if they may be combined. The anonymous opening opinion
never combines them. This is independent of the protection test. -/
def mixedExemption (speaker : Option Person) (r : Reading) (i : Right) (s : Nat) : Prop :=
  (combine speaker r i ∧ 2 * s ≤ s + s) ∨ 2 * s ≤ s

theorem mixed_difference (i : Right) (s : Nat) (hs : 0 < s) :
    (mixedExemption (some «rabbi-yose-b-chalafta») .potential i s ∧
      ¬ mixedExemption none .potential i s) ↔ i = .absent := by
  cases i <;> simp [mixedExemption, combine] <;> omega

/-! ## Which standing grain protects a forgotten sheaf? Peah 6:6:1,3 -/

/-- MODELING: each entry is a nearby patch of standing grain, possibly
a single stalk. Eligibility means it is not legally forgotten.
Hold the physical relation to the sheaf fixed. -/
structure Patch where
  eligible : Prop
  own : Prop
  sameKind : Prop

/-- DISPUTE: Rabbi accepts a neighbor's grain and wheat protecting
barley. The Sages require the owner's grain of the same kind.
The model applies both tests to each candidate independently. -/
def protects (speaker : Option Person) (nearby : List Patch) : Prop :=
  ∃ patch ∈ nearby, patch.eligible ∧
    (speaker = some «rabi» ∨ (speaker = none ∧ patch.own ∧ patch.sameKind))

theorem sages_imply_rabbi (nearby : List Patch) (h : protects none nearby) :
    protects (some «rabi») nearby := by
  obtain ⟨patch, mem, eligible, _⟩ := h
  exact ⟨patch, mem, eligible, Or.inl rfl⟩

theorem protection_differs_iff (nearby : List Patch) :
    (protects (some «rabi») nearby ∧ ¬ protects none nearby) ↔
    (∃ p ∈ nearby, p.eligible) ∧
    (∀ p ∈ nearby, p.eligible → p.own → ¬ p.sameKind) := by
  simp [protects]

theorem separate_witnesses :
    let ownWheat : Patch := ⟨True, True, False⟩
    let neighborsBarley : Patch := ⟨True, False, True⟩
    let nearby := [ownWheat, neighborsBarley]
    (∃ p ∈ nearby, p.eligible ∧ p.own) ∧
    (∃ p ∈ nearby, p.eligible ∧ p.sameKind) ∧
    protects (some «rabi») nearby ∧ ¬ protects none nearby := by
  simp [protects]

end Talmud.Sheaves
