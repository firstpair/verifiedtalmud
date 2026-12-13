import VerifiedTalmud.Catalog

namespace Talmud.NamesakeReport
open Catalog
set_option autoImplicit false

/-! DISPUTE a possible namesake, not a proven second claimant.
MODEL a local search among candidates matching the report. -/
def unique (fitsReport : Person → Prop) (target : Person) :=
  ∀ p, fitsReport p → p = target
def localOnly (fitsReport town : Person → Prop) (target : Person) :=
  ∀ p, fitsReport p → town p → p = target

theorem missing_condition (m t : Person → Prop)
    (h : localOnly m t «yitzhak-the-exilarch») :
    unique m «yitzhak-the-exilarch» ↔
      ∀ p, m p → p ≠ «yitzhak-the-exilarch» → t p := by
  unfold unique
  unfold localOnly at h
  grind

theorem remote_counterexample (p : Person) (h : p ≠ «yitzhak-the-exilarch») :
    ∃ m t : Person → Prop, m «yitzhak-the-exilarch» ∧ t «yitzhak-the-exilarch» ∧
      localOnly m t «yitzhak-the-exilarch» ∧ ¬unique m «yitzhak-the-exilarch» := by
  exact ⟨fun x => x = p ∨ x = «yitzhak-the-exilarch»,
    fun x => x = «yitzhak-the-exilarch»,Or.inr rfl,rfl,
    fun _ _ k => k,fun k => h (k p (Or.inl rfl))⟩

theorem local_failure (m t : Person → Prop)
    (h : ¬localOnly m t «yitzhak-the-exilarch») : ¬unique m «yitzhak-the-exilarch» :=
  fun k => h (fun p a _ => k p a)

end Talmud.NamesakeReport
