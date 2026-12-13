import VerifiedTalmud.Catalog

namespace Talmud.CourtyardClaims
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Bava Kamma 1:2:3,6. Account for civil claims.
Keep grounds of liability distinct from the amount collected. -/

inductive Cause where | ordinary | firstCase | established
  deriving DecidableEq

/-- Ordinary refers to tooth and foot. The other two cases refer
to the listed second class with the two statuses tam and muad. -/
structure Access where
  claimant : Bool
  owner : Bool

def covered (a : Access) (c : Cause) :=
  if a.claimant = a.owner then c ≠ .ordinary else a.claimant = true

theorem same_profile (a b : Access) :
    (∀ c, covered a c ↔ covered b c) ↔
      (a.claimant = b.claimant ∧ a.owner = b.owner) ∨
      (a.claimant = a.owner ∧ b.claimant = b.owner) := by
  constructor
  · intro h
    have h₁ := h .ordinary
    have h₂ := h .firstCase
    simp [covered] at h₁ h₂
    grind
  · intro h c
    unfold covered
    grind

/-- Rabbi Yasa's courtyard report tested against the detailed baraita.
Reading "liable" as some covered causes and as every cause differ. -/
inductive Reading where | someCases | everyCase

def reading (v : Reading) (a : Access) :=
  match v with
  | .someCases => ∃ c, covered a c
  | .everyCase => ∀ c, covered a c

theorem scope_difference (a : Access) :
    (reading .someCases a ∧ ¬ reading .everyCase a) ↔ a.claimant = a.owner := by
  cases a with
  | mk x y =>
    cases x <;> cases y <;> simp [reading,covered] <;>
      exact ⟨.firstCase,by decide⟩

/-- In the shared and neither cases count value in half-units,
so no rounding is needed. -/
def due (c : Cause) (loss : Nat) :=
  match c with | .ordinary => 0 | .firstCase => loss | .established => 2 * loss

theorem identifiable (loss : Nat) :
    (∀ a b, due a loss = due b loss → a = b) ↔ 0 < loss := by
  constructor
  · intro h
    have f := h .ordinary .firstCase
    simp [due] at f
    omega
  · intro h a b
    cases a <;> cases b <;> simp [due] <;> omega

/-- 1:2:3. Three opinions about the dimensional test in the
damage branch. The "full size of what fell" comparison below uses
a scalar extent as a reading, not an agreed geometry. -/
inductive Assessment where | any | fixed | relative
  deriving DecidableEq

def source : Assessment → Option Person
  | .any => none
  | .fixed => some «sumkhos»
  | .relative => some «rabbi-elazar-hakappar»

def qualifies (v : Assessment) (depth length width extent : Nat) : Prop :=
  match v with
  | .any => 0 < depth
  | .fixed => 3 ≤ depth ∧ 4 ≤ length ∧ 4 ≤ width
  | .relative => extent ≤ depth

theorem footprint_independence (v : Assessment) (h : source v = some «sumkhos»)
    (d l w s : Nat) :
    (qualifies .any d l w s ∧ ¬ qualifies v d l w s) ↔
    0 < d ∧ (d < 3 ∨ min l w < 4) := by
  cases v <;> simp [source,«sumkhos»,«rabbi-elazar-hakappar»,qualifies] at *
  omega

theorem relative_split (v : Assessment) (h : source v = some «rabbi-elazar-hakappar»)
    (a b d l w : Nat) :
    (qualifies v d l w a ∧ ¬ qualifies v d l w b) ↔ a ≤ d ∧ d < b := by
  cases v <;> simp [source,«sumkhos»,«rabbi-elazar-hakappar»,qualifies] at *

theorem equivalence_for_all_depths (v w : Assessment)
    (a : source v = some «sumkhos») (b : source w = some «rabbi-elazar-hakappar»)
    (l width s : Nat) :
    (∀ d, qualifies v d l width s ↔ qualifies w d l width s) ↔
      4 ≤ l ∧ 4 ≤ width ∧ s = 3 := by
  cases v <;> cases w <;> simp [source,«sumkhos»,«rabbi-elazar-hakappar»] at a b
  simp only [qualifies]
  constructor
  · intro h
    have hs := h s
    have ht := h 3
    omega
  · intro h d
    omega

end Talmud.CourtyardClaims
