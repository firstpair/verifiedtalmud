import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 4:4:2. Eliezer compares testimony to a deposit. Responses narrow the comparison by an oath, no officiating priest, and the treatment of intentional and accidental cases alike.
MODEL: cumulative restrictions on candidate comparisons using the shared disjunction.
-/
namespace Talmud.ComparisonFilters
open Catalog

def analogue (v : Person) (oath priest equal : Prop) :=
  v = «rabbi-eliezer-b-hyrcanus» ∧ oath ∧ ¬priest ∧ equal

theorem firstFailure (o p e : Prop) :
    ¬ analogue «rabbi-eliezer-b-hyrcanus» o p e ↔
      ¬o ∨ (o ∧ p) ∨ (o ∧ ¬p ∧ ¬e) := by
  simp [analogue]
  grind

theorem minimal (a b c : Prop) :
    (∀ o p e, ((a → o) ∧ (b → ¬p) ∧ (c → e)) →
      analogue «rabbi-eliezer-b-hyrcanus» o p e) ↔ a ∧ b ∧ c := by
  constructor
  · intro h
    have t := h a (¬b) c ⟨id,fun k n => n k,id⟩
    simp [analogue] at t
    exact t
  · simp [analogue]
    grind

inductive TextCase where
  | deposit | testimony
  deriving DecidableEq

def matched (v : Person) (oath priest equal : TextCase → Prop) :=
  ∀ t, analogue v (oath t) (priest t) (equal t)

theorem needsAnalogy (o p e : TextCase → Prop)
    (h : matched «rabbi-eliezer-b-hyrcanus» o p e) :
    (o .deposit ↔ o .testimony) ∧ (p .deposit ↔ p .testimony) ∧
    (e .deposit ↔ e .testimony) ∧
    ∃ money : TextCase → Prop, money .deposit ∧ ¬money .testimony := by
  have a := h .deposit
  have b := h .testimony
  unfold analogue at a b
  refine ⟨?_,?_,?_,(· = .deposit),rfl,by decide⟩ <;> grind

end Talmud.ComparisonFilters
