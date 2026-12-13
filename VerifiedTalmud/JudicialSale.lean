import VerifiedTalmud.Catalog

namespace Talmud.JudicialSale
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Ketubot 11:6:1–5. Focus on the local
account of announcements and stopping at the appraisal. Keep
an intended decision distinct from a completed judgment. -/

inductive Fund where | orphan | temple
  deriving DecidableEq

def days : Fund → Nat
  | .orphan => 30
  | .temple => 60

/-- Morning and evening numbered from 1. These are the scheduled
opportunities if the process is not stopped earlier. -/
def scheduled (f : Fund) (n : Nat) := 0 < n ∧ n ≤ 2 * days f

theorem second_month (n : Nat) :
    (scheduled .temple n ∧ ¬ scheduled .orphan n) ↔
    0 < n - 60 ∧ scheduled .orphan (n-60) := by
  simp [scheduled,days]
  omega

/-- Model Rabbi Yudan's reading by taking the first offer equal to
the appraisal. The comparison run assumes the full scheduled term. -/
inductive EndRule where | scheduledEnd | onAppraisal
  deriving DecidableEq

def speaker : EndRule → Option Person
  | .scheduledEnd => none
  | .onAppraisal => some «rabbi-yudan»

def openAt (v : EndRule) (offer : Nat → Nat) (estimate n : Nat) :=
  scheduled .temple n ∧
  (v = .scheduledEnd ∨ ∀ k, 0 < k → k < n → offer k ≠ estimate)

theorem early_close (v : EndRule) (a : speaker v = some «rabbi-yudan»)
    (bid : Nat → Nat) (price n : Nat) :
    (openAt .scheduledEnd bid price n ∧ ¬ openAt v bid price n) ↔
    scheduled .temple n ∧ ∃ k, 0 < k ∧ k < n ∧ bid k = price := by
  cases v <;> simp [speaker,openAt] at *
  grind

theorem first_offer_forces_close (v : EndRule) (a : speaker v = some «rabbi-yudan»)
    (bid : Nat → Nat) (price n : Nat) (valid : scheduled .temple n)
    (first : bid n = price) (prev : ∀ k, 0 < k → k < n → bid k ≠ price)
    (t : Nat) : openAt v bid price t ↔ 0 < t ∧ t ≤ n := by
  cases v <;> simp [speaker] at a
  simp [openAt,scheduled,days] at valid ⊢
  constructor
  · rintro ⟨⟨pos,_⟩,h⟩
    exact ⟨pos,Nat.le_of_not_lt (fun e => h n valid.1 e first)⟩
  · rintro ⟨pos,e⟩
    exact ⟨⟨pos,by omega⟩,fun k hk lt => prev k hk (by omega)⟩

theorem more_matches_shorten (v : EndRule) (a : speaker v = some «rabbi-yudan»)
    (x y : Nat → Nat) (p n : Nat)
    (preserve : ∀ k, 0 < k → k < n → x k = p → y k = p)
    (hy : openAt v y p n) : openAt v x p n := by
  cases v <;> simp [speaker] at a
  simp [openAt] at hy ⊢
  exact ⟨hy.1, fun k h l e => hy.2 k h l (preserve k h l e)⟩

/-- 11:6:5. The grandson's intervention separates the positions
Rabbi considered and adopted. Compare only an exact sixth error,
reading the announcement provision as shared in this case. -/
inductive Stage where | intended | adopted
  deriving DecidableEq

def intervention : Stage → Option Person
  | .intended => none
  | .adopted => some «rabbi-elazar-b-parta-grandson»

def follows : Stage → Option Person
  | .intended => none
  | .adopted => some «rabban-shimon-b-gamliel-(ii)»

def upheld (s : Stage) (announced : Bool) := announced ∨ s = .adopted

theorem when_revision_matters (s : Stage)
    (h : intervention s = some «rabbi-elazar-b-parta-grandson») (announced : Bool) :
    (upheld s announced ∧ ¬ upheld .intended announced) ↔ announced = false := by
  cases s <;> simp [intervention,upheld] at *

theorem announcement_does_not_identify :
    ∃ a b, upheld a true ∧ upheld b true ∧ intervention a = none ∧
      intervention b = some «rabbi-elazar-b-parta-grandson» ∧
      follows b = some «rabban-shimon-b-gamliel-(ii)» ∧ ¬ upheld a false := by
  exact ⟨.intended,.adopted, Or.inl rfl, Or.inl rfl,rfl,rfl,rfl,by simp [upheld]⟩

end Talmud.JudicialSale
