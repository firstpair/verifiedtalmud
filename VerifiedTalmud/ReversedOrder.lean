import VerifiedTalmud.Catalog

namespace Talmud.ReversedOrder
open Catalog
set_option autoImplicit false

/-! SOURCE: Keritot 20a:4–8. Rava's answer concerns reversing
the order of two intended acts. Do not conflate it with forgetting
one's initial intention or acting entirely unawares. -/
inductive Reading where | byKind | allPairs

def reporter : Reading → Person
  | .byKind => «rabbi-shimon-shezuri»
  | .allPairs => «rabbi-yehudah-b-ilai»

/-- MODELING: both fruits were picked, modeled by distinct times.
Kinds may coincide even though the intended objects are different. -/
def disputed {α : Type} (v : Reading) (x y : α) (first second : Nat) :=
  second < first ∧ (v = .allPairs ∨ x ≠ y)

theorem disagreement {α : Type} (v w : Reading)
    (hv : reporter v = «rabbi-shimon-shezuri»)
    (hw : reporter w = «rabbi-yehudah-b-ilai»)
    (x y : α) (a b : Nat) :
    (¬ (disputed v x y a b ↔ disputed w x y a b)) ↔ b < a ∧ x = y := by
  cases v <;> cases w <;>
    simp [reporter,«rabbi-shimon-shezuri»,«rabbi-yehudah-b-ilai»,disputed] at *

theorem unanimous_dispute {α : Type} (x y : α) (a b : Nat) :
    (∀ v, disputed v x y a b) ↔ b < a ∧ x ≠ y := by
  constructor
  · intro h
    simpa [disputed] using h .byKind
  · exact fun h _ => ⟨h.1,Or.inr h.2⟩

theorem no_kind_blind_test (v : Reading)
    (hv : reporter v = «rabbi-shimon-shezuri») :
    ¬ ∃ test : Nat → Nat → Prop, ∀ (x y : Bool) a b,
      test a b ↔ disputed v x y a b := by
  rintro ⟨test,h⟩
  have k := (h true true 1 0).symm.trans (h true false 1 0)
  cases v <;> simp [reporter,«rabbi-shimon-shezuri»,«rabbi-yehudah-b-ilai»,disputed] at *

/-- SOURCE: The lamp argument uses non-lateness of the act meant
to come first. It makes no category comparison. -/
def respects (a b : Nat) := ¬ b < a

theorem simultaneous_boundary (a b : Nat) :
    respects a b ∧ ¬ a < b ↔ a = b := by
  unfold respects
  omega

theorem coarsening (clock : Nat → Nat) (ordered : ∀ i j, i ≤ j → clock i ≤ clock j)
    (a b : Nat) :
    (respects (clock a) (clock b) ∧ ¬ respects a b) ↔
      b < a ∧ clock a = clock b := by
  unfold respects
  have x := ordered a b
  have y := ordered b a
  omega

theorem records_both_acts_insufficient :
    ¬ ∃ test : Nat → Nat → Prop, ∀ a b, test (min a b) (max a b) ↔ respects a b := by
  rintro ⟨test,h⟩
  have x := h 0 1
  have y := h 1 0
  simp [respects] at x y
  exact y x

end Talmud.ReversedOrder
