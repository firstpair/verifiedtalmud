import VerifiedTalmud.Catalog

namespace Talmud.EstimatedTithe
open Catalog
set_option autoImplicit false

/-! Separate a prescribed proportion from the procedure used
to designate a portion. -/
inductive Gift where | primary | fromTithe
inductive Interpretation where | objection | analogy
def source : Interpretation → Option Person
  | .objection => none
  | .analogy => some «abba-elazar-b-gimmel»

def byEstimate (i : Interpretation) (g : Gift) :=
  g = .primary ∨ i = .analogy

theorem decisive (i : Interpretation) :
    (∀ g, byEstimate i g) ↔ source i = some «abba-elazar-b-gimmel» := by
  cases i
  · exact iff_of_false (fun h => by have k := h .fromTithe; simp [byEstimate] at k) (by decide)
  · exact iff_of_true (fun _ => Or.inr rfl) rfl

theorem uniform (g : Gift) :
    (∀ i, byEstimate i g) ↔ g = .primary := by
  constructor
  · intro h
    exact (h .objection).resolve_right (by simp)
  · exact fun h _ => Or.inl h

theorem calculation_insufficient :
    ¬∃ f : Prop → Gift, ∀ g, f (byEstimate .analogy g) = g := by
  rintro ⟨f,h⟩
  have a := h .primary
  have b := h .fromTithe
  simp [byEstimate] at a b
  exact (by simp : Gift.primary ≠ .fromTithe) (a.symm.trans b)

def exactTenth (base taken : Nat) := 10*taken = base

theorem unique_target (base x y : Nat) (a : exactTenth base x) (b : exactTenth base y) : x = y := by
  unfold exactTenth at *
  omega

theorem procedure_not_ratio (i : Interpretation)
    (s : source i = some «abba-elazar-b-gimmel») (n : Nat) :
    byEstimate i .fromTithe ∧ exactTenth (10*n) n ∧ ¬exactTenth (10*n) (n+1) := by
  exact ⟨(decisive i).mpr s _,rfl,by unfold exactTenth; omega⟩

end Talmud.EstimatedTithe
