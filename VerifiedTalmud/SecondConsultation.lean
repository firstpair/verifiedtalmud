import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 19:1:4. The order of Bar Marinus's consultations changes in Yudan's account. Simon permits, Immi forbids.
MODEL: only these two consultations. Simon lacks an unambiguous identifier and is represented by the positive answer.
-/
namespace Talmud.SecondConsultation
open Catalog

def reports (client : Person) (first second : Bool) :=
  client = «bar-marinus» ∧ first ≠ second

def refusal (v : Person) (answer : Bool) := v = «rabbi-ammi» ∧ answer=false

def revised (v : Person) (first second : Bool) :=
  v = «rabbi-yudan» ∧ refusal «rabbi-ammi» first ∧ second=true

theorem reconstruction (a b : Bool) (r : reports «bar-marinus» a b) :
    (revised «rabbi-yudan» a b ↔ a ≠ true) ∧
    (revised «rabbi-yudan» a b ↔ ¬ refusal «rabbi-ammi» b) := by
  cases a <;> cases b <;> simp_all [reports,revised,refusal]

theorem noSymmetry :
    ¬ ∃ legal : Bool → Bool → Prop,
      (∀ a b, legal a b ↔ legal b a) ∧
      (∀ a b, reports «bar-marinus» a b → (legal a b ↔ a=true)) := by
  rintro ⟨p,s,k⟩
  have a := k true false ⟨rfl,by decide⟩
  have b := k false true ⟨rfl,by decide⟩
  have := s true false
  grind

end Talmud.SecondConsultation
