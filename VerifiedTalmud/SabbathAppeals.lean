import VerifiedTalmud.Catalog

namespace Talmud.SabbathAppeals
open Catalog

/- SOURCE: Jerusalem Taanit 3:8:1–2.
MODELING: Separate purpose from occasions. Model only the cases listed and the epidemic addition. No joint position attributed to Yose and Simeon. -/

inductive Occasion where | town | river | ship | epidemic
inductive Aim where | help | cry
def purpose (p : Person) (a : Aim) := p = «rabbi-yose-b-chalafta» ∧ a = .help
def additional (p : Person) (e : Occasion) :=
  e ≠ .epidemic ∨ p = «shimon-hatimni»
def standard (e : Occasion) := e ≠ .epidemic

theorem dissent (e : Occasion) :
    additional «shimon-hatimni» e ∧ ¬ standard e ↔ e = .epidemic := by
  simp [additional,standard]

theorem contrast (e : Occasion) (a : Aim) :
    standard e ∧ ¬ (standard e ∧ purpose «rabbi-yose-b-chalafta» a) ↔
    e ≠ .epidemic ∧ a = .cry := by
  cases a <;> simp [standard,purpose]

theorem independent :
    ∃ r t : Occasion → Aim → Prop,
      (∀ e a, standard e → (r e a ↔ purpose «rabbi-yose-b-chalafta» a) ∧
        (t e a ↔ purpose «rabbi-yose-b-chalafta» a)) ∧
      (∀ e, (∃ a, r e a) ↔ additional «shimon-hatimni» e) ∧
      (∀ e, (∃ a, t e a) ↔ additional «shimon-hatimni» e) ∧
      r .epidemic .cry ∧ ¬ t .epidemic .cry := by
  refine ⟨fun e a => e = .epidemic ∨ a = .help,fun _ a => a = .help,?_,?_,?_,?_⟩
  · intro e a h
    unfold standard at h
    simp [purpose,h]
  · exact fun _ => ⟨fun _ => Or.inr rfl,fun _ => ⟨.help,Or.inr rfl⟩⟩
  · exact fun _ => ⟨fun _ => Or.inr rfl,fun _ => ⟨.help,rfl⟩⟩
  · exact ⟨Or.inl rfl,by simp⟩

end Talmud.SabbathAppeals
