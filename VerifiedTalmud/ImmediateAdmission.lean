import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:3:1. Simeon's inference contrasts two kinds of national restriction.
MODEL: conditional countermodel to inferring the shorter rule from the male cases alone.
-/
namespace Talmud.ImmediateAdmission
open Catalog

def shorter (v : Person) (female elapsed : Prop) :=
  v = «shimon-bar-yochai» ∧ (female ∨ elapsed)

theorem exactDispute (female elapsed : Prop) :
    (shorter «shimon-bar-yochai» female elapsed ∧ ¬ elapsed) ↔
      female ∧ ¬ elapsed := by
  simp [shorter]
  grind

theorem insufficient (elapsed : Prop) :
    (∃ rule : Prop → Prop, (rule False ↔ shorter «shimon-bar-yochai» False elapsed) ∧
      (∀ f, rule f ↔ elapsed) ∧ ¬ rule True) ↔ ¬ elapsed := by
  constructor
  · rintro ⟨r,_,h,n⟩
    exact fun e => n ((h True).mpr e)
  · intro h
    exact ⟨fun _ => elapsed,by simp [shorter],fun _ => Iff.rfl,h⟩

/-- The disputed bridge: the women covered in the stricter case remain covered in the milder case. -/
theorem requiredBridge (rule : Prop → Prop → Prop)
    (male : ∀ t, rule False t ↔ t) :
    (∀ f t, f → rule f t) ↔
      ∀ f t, rule f t ↔ shorter «shimon-bar-yochai» f t := by
  constructor
  · intro bridge f t
    by_cases h : f
    · simp [shorter,h,bridge True t trivial]
    · simp [shorter,h,male]
  · intro h f t a
    exact (h f t).mpr ⟨rfl,Or.inl a⟩

end Talmud.ImmediateAdmission
