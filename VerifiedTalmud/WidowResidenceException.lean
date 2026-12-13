import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:4:1-2. The heirs’ residence condition yields to the joint youth objection to protect reputation.
MODEL: Assume the objection is raised and consider only the residence bar.
-/
namespace Talmud.WidowResidenceException
open Catalog

def support (resident young heirsYoung : Prop) := resident ∨ young ∧ heirsYoung

theorem criterion (r y h : Prop) :
    support r y h ∧ ¬support r False h ↔ ¬r ∧ y ∧ h := by
  simp [support] at * <;> grind

theorem boundary (r y h : Prop) :
    (support r y False ∨ support r False h) ↔ r := by
  simp [support] at * <;> grind

end Talmud.WidowResidenceException
