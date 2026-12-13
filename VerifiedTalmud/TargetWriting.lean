import VerifiedTalmud.Catalog

namespace Talmud.TargetWriting
open Catalog
set_option autoImplicit false

/-! Sotah 20b:1–6. Distinguish original purpose, personal
designation, and the later act of erasure. The two objections
are possibilities, not rulings attributed to their authors. -/
inductive Origin where | study | other | intended
  deriving DecidableEq
inductive Proposal where | notReassigned | ritualPurpose

def author : Proposal → Person
  | .notReassigned => «rav-pappa»
  | .ritualPurpose => «rav-nahman-b-yitzhak»

def usable (v : Proposal) (o : Origin) :=
  match v with
  | .notReassigned => o ≠ Origin.other
  | .ritualPurpose => o ≠ Origin.study

theorem objection (v : Proposal) :
    ¬ (usable v .study ↔ usable v .other) := by
  cases v <;> simp [usable]

theorem unique_common (o : Origin) :
    (∀ v, usable v o) ↔ o = .intended := by
  constructor
  · intro h
    have x := h .notReassigned
    have y := h .ritualPurpose
    cases o <;> simp [usable] at *
  · rintro rfl v
    cases v <;> simp [usable]

theorem direction (v : Proposal) :
    (usable v .study ∧ ¬ usable v .other ↔ author v = «rav-pappa») ∧
    (usable v .other ∧ ¬ usable v .study ↔ author v = «rav-nahman-b-yitzhak») := by
  cases v <;> simp [usable,author,«rav-pappa»,«rav-nahman-b-yitzhak»]

inductive Reuse where | first | permits
def speaker : Reuse → Option Person
  | .first => none
  | .permits => some «rabbi-achai-b-yoshiah»

def personal (r : Reuse) (written erased : Prop) :=
  erased ∧ (r = .permits ∨ written)

theorem stage_matters (r : Reuse) (h : speaker r = some «rabbi-achai-b-yoshiah»)
    (writing erasure : Prop) :
    (personal r writing erasure ∧ ¬ personal .first writing erasure) ↔
    erasure ∧ ¬ writing := by
  cases r <;> simp [speaker,personal] at *
  grind

theorem compatible_with_get (r : Reuse) (h : speaker r = some «rabbi-achai-b-yoshiah»)
    {α : Type} (name : α → Nat) (x y : α) (same : name x = name y)
    (different : x ≠ y) :
    personal r (x = y) True ∧ ¬ (name x = name y → x = y) := by
  cases r <;> simp [speaker,personal,same,different] at *

end Talmud.TargetWriting
