import VerifiedTalmud.Catalog
/-! 54a:3. Compare full leavening with the lesser classification, both sufficient for the quoted restriction. -/
namespace Talmud.AppleDough
open Catalog

def readings (v : Option Person) (full lesser : Prop) :=
  if v = some «rabbi-hanina-b-gamliel» then full else ¬ full ∧ lesser

theorem commonOutcome (v : Option Person) (f l : Prop) (h : readings v f l) : f ∨ l := by
  unfold readings at h
  split at h <;> grind

theorem insufficient (f l : Prop) : (readings (some «rabbi-hanina-b-gamliel») f l ∨ readings none f l) ↔ f ∨ l := by
  simp [readings]
  grind

theorem distinct (f l : Prop) : ¬ (readings (some «rabbi-hanina-b-gamliel») f l ∧ readings none f l) := by
  simp [readings]
  grind

end Talmud.AppleDough
