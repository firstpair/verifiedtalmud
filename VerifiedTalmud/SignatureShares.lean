import VerifiedTalmud.Catalog

namespace Talmud.SignatureShares
open Catalog
set_option autoImplicit false

/-! Ketubot 21a. One quarter is q monetary units. Test the
survivor's contribution only. Other testimony is assumed adequate.
A separate model below treats the two-living-signatory case. -/
inductive Basis where | handwriting | amount
  deriving DecidableEq

def endorsed : Basis → Person
  | .handwriting => «rabi»
  | .amount => «shmuel-(amora)»

/-- Credit on the surviving signature. In the handwriting model
a second witness confirms that signature with him. A court sample
obviates his testimony on his own signature. -/
def own (v : Basis) (sample : Bool) (q : Nat) :=
  if sample then 0 else if v = .amount then 2*q else q

def within (v : Basis) (sample : Bool) (q extra : Nat) :=
  own v sample q + extra ≤ 2*q

theorem single_outsider (v : Basis) (q : Nat) (h : 0 < q) :
    within v false q q ↔ endorsed v = «rabi» := by
  cases v <;> simp [endorsed,«rabi»,«shmuel-(amora)»,within,own] <;> omega

theorem excessive (v : Basis) (h : endorsed v = «shmuel-(amora)»)
    (q : Nat) : own v false q + q = 3*q := by
  cases v <;> simp [endorsed,«rabi»,«shmuel-(amora)»,own] at *
  omega

theorem extra_share (v : Basis) (h : endorsed v = «shmuel-(amora)»)
    (q extra : Nat) :
    (within v true q extra ∧ ¬ within v false q extra) ↔ 0 < extra ∧ extra ≤ 2*q := by
  cases v <;> simp [endorsed,«rabi»,«shmuel-(amora)»,within,own] at *
  omega

theorem robust (q : Nat) (h : 0 < q) (sample : Bool) :
    (∀ v, within v sample q q) ↔ sample = true := by
  constructor
  · intro k
    have x := k .amount
    cases sample <;> simp [within,own] at * <;> omega
  · rintro rfl v
    simp [within,own]; omega

/-- Both signers testify for themselves. Cross-testimony is the
only additional evidence allowed in this comparison. -/
def ratifies (v : Basis) (left right : Prop) :=
  v = .amount ∨ left ∧ right

theorem protects_orphans (l r : Prop) : (∀ v, ratifies v l r) ↔ l ∧ r := by
  constructor
  · intro h
    simpa [ratifies] using h .handwriting
  · exact fun h _ => Or.inr h

theorem ambiguous_precedent :
    ¬ ∃ infer : Prop → Person, ∀ v, infer (ratifies v True True) = endorsed v := by
  rintro ⟨f,h⟩
  have x := h .amount
  have y := h .handwriting
  simp [ratifies, endorsed] at x y
  exact (by decide : «shmuel-(amora)» ≠ «rabi») (x.symm.trans y)

end Talmud.SignatureShares
