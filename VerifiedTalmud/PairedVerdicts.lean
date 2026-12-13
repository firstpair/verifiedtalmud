import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 33b:11. One ruling each, with their assignments initially unknown.
MODEL: first slot records the cancellation dispute. The inference
requires transferring the court-authority rationale to that slot.
-/
namespace Talmud.PairedVerdicts
open Catalog

def testimony (transmitter x y : Person) :=
  transmitter = «rav-shmuel-b-yehudah» ∧
  ((x = «rabi» ∧ y = «rabban-shimon-b-gamliel-(ii)») ∨
   (x = «rabban-shimon-b-gamliel-(ii)» ∧ y = «rabi»))

def transfer (objector x : Person) :=
  objector = «perata-son-of-rabbi-elazar» ∧ x = «rabban-shimon-b-gamliel-(ii)»

theorem second (x y : Person) (h : testimony «rav-shmuel-b-yehudah» x y) :
    transfer «perata-son-of-rabbi-elazar» x ↔ y = «rabi» := by
  unfold transfer
  unfold testimony at h
  have ne : «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  grind

theorem unique (x y z : Person)
    (a : testimony «rav-shmuel-b-yehudah» x y)
    (b : testimony «rav-shmuel-b-yehudah» x z) : y=z := by
  have ne : «rabi» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold testimony at *
  grind

theorem missingClue :
    ∃ x y, testimony «rav-shmuel-b-yehudah» x y ∧ testimony «rav-shmuel-b-yehudah» y x ∧ x ≠ y := by
  exact ⟨«rabi»,«rabban-shimon-b-gamliel-(ii)»,⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,⟨rfl,Or.inr ⟨rfl,rfl⟩⟩,by decide⟩

end Talmud.PairedVerdicts
