import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 10:8:1–3. The guarantor is one of three exceptions to a
reported rule about practice. Lack of that presumption is not a contrary ruling.
MODEL: only the immediate availability of recourse against the guarantor.
-/

namespace Talmud.GuarantorLimits
open Catalog

def recourse (sage : Person) (land choice : Prop) :=
  (sage = «rabban-shimon-b-gamliel-(ii)» ∧ ¬land) ∨
  (sage = «rabbi-yochanan-b-napacha» ∧ (¬land ∨ choice))

theorem disputedRegion (land choice : Prop) :
    (recourse «rabbi-yochanan-b-napacha» land choice ∧
      ¬ recourse «rabban-shimon-b-gamliel-(ii)» land choice) ↔ land ∧ choice := by
  simp [recourse, «rabbi-yochanan-b-napacha», «rabban-shimon-b-gamliel-(ii)»]
  grind

theorem choiceMatters (land : Prop) :
    (recourse «rabbi-yochanan-b-napacha» land True ∧
      ¬ recourse «rabbi-yochanan-b-napacha» land False) ↔ land := by
  simp [recourse, «rabbi-yochanan-b-napacha», «rabban-shimon-b-gamliel-(ii)»]

theorem bothAllow (land choice : Prop) :
    (recourse «rabbi-yochanan-b-napacha» land choice ∧
      recourse «rabban-shimon-b-gamliel-(ii)» land choice) ↔ ¬land := by
  simp [recourse, «rabbi-yochanan-b-napacha», «rabban-shimon-b-gamliel-(ii)»]
  grind

inductive Case where | surety | sidon | lastProof | other

def presumption (reporter : Person) (mishnah : Prop) (follows : Case → Prop) :=
  reporter = «rebbi-immi-b-qorha» ∧ (mishnah → follows .other)

theorem exceptionOpen :
    ∃ f g, presumption «rebbi-immi-b-qorha» True f ∧
      presumption «rebbi-immi-b-qorha» True g ∧
      f .surety ∧ ¬g .surety ∧ ∀ c, c ≠ .surety → (f c ↔ g c) := by
  refine ⟨fun _ => True, fun c => c ≠ .surety, ⟨rfl, fun _ => trivial⟩,
    ⟨rfl, fun _ => by simp⟩, trivial, fun h => h rfl, ?_⟩
  intro c hc
  exact ⟨fun _ => hc, fun _ => trivial⟩

end Talmud.GuarantorLimits
