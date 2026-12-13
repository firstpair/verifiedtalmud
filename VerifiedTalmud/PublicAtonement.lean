import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:6:1,6. The theft concerns a sin offering.
DISPUTE: Ulla bar Yishmael and Reish Lakish motivate the same public rule
by adjustments to opposite baselines. Restore the missing negative in
Ulla's אפילו [ ] נודעה following the translator and the contrast.
MODELING: atonement is separate from permission to steal or offer. Test
the headcount and an analogy about manifest defects without identifying them.
-/

namespace Talmud.PublicAtonement
open Catalog

def strict (sage : Person) : Prop := sage = «rabbi-shimon-b-lakish»

def afterAdjustment (sage : Person) (known : Prop) : Prop :=
  (sage = «ulla-bar-yishmael» ∧ (strict sage ∨ ¬known)) ∨
  (sage = «rabbi-shimon-b-lakish» ∧ strict sage ∧ ¬known)

theorem sameObservation (known : Prop) :
    (afterAdjustment «ulla-bar-yishmael» known ↔
     afterAdjustment «rabbi-shimon-b-lakish» known) ∧
    ¬(strict «ulla-bar-yishmael» ↔ strict «rabbi-shimon-b-lakish») := by
  simp [afterAdjustment, strict, «ulla-bar-yishmael», «rabbi-shimon-b-lakish»]

def intervenes (sage : Person) (known : Prop) :=
  ¬(strict sage ↔ afterAdjustment sage known)

theorem exclusiveChanges (known : Prop) :
    (intervenes «ulla-bar-yishmael» known ↔ ¬known) ∧
    (intervenes «rabbi-shimon-b-lakish» known ↔ known) := by
  simp [intervenes, afterAdjustment, strict, «ulla-bar-yishmael», «rabbi-shimon-b-lakish»]

def publicity (reporter : Person) (people : Nat) :=
  reporter = «rebbi-gorion» ∧ 3 ≤ people

theorem newDisclosure (prior extra : Nat) :
    (afterAdjustment «ulla-bar-yishmael» (publicity «rebbi-gorion» prior) ∧
      ¬afterAdjustment «rabbi-shimon-b-lakish» (publicity «rebbi-gorion» (prior+extra))) ↔
      prior < 3 ∧ 3 - prior ≤ extra := by
  simp [afterAdjustment, strict, publicity, «ulla-bar-yishmael», «rabbi-shimon-b-lakish»]
  omega

theorem overlappingAudiences (a b common : Nat) (_ca : common ≤ a) (_cb : common ≤ b)
    (smallA : ¬publicity «rebbi-gorion» a) (smallB : ¬publicity «rebbi-gorion» b) :
    publicity «rebbi-gorion» (a+b-common) ↔
      (common = 0 ∧ a+b ≥ 3) ∨ (common = 1 ∧ a = 2 ∧ b = 2) := by
  simp [publicity] at *
  omega

/-- Impose only the necessary condition expressed by the analogy. -/
def apparentCondition (sage : Person) (reject obvious : Prop) :=
  sage = «rabbi-yonatan» ∧ (reject → obvious)

theorem compatibility (n : Nat) (manifest : Prop) :
    apparentCondition «rabbi-yonatan»
      (¬afterAdjustment «rabbi-shimon-b-lakish» (publicity «rebbi-gorion» n)) manifest ↔
    (3 ≤ n → manifest) := by
  simp [apparentCondition, afterAdjustment, strict, publicity,
    «ulla-bar-yishmael», «rabbi-shimon-b-lakish»]

theorem noNumericalCutoff :
    ¬∃ recover : Prop → Prop, ∀ n manifest,
      apparentCondition «rabbi-yonatan» (publicity «rebbi-gorion» n) manifest →
      (recover manifest ↔ publicity «rebbi-gorion» n) := by
  rintro ⟨f, h⟩
  have few := h 2 True ⟨rfl, fun _ => trivial⟩
  have many := h 3 True ⟨rfl, fun _ => trivial⟩
  have bad := few.mp (many.mpr ⟨rfl, Nat.le_refl _⟩)
  exact (by decide : ¬3 ≤ 2) bad.2

/-- If only the public case were known to fail, there would be no
way to infer from the final rule alone whether there was a relaxation. -/
theorem withoutRestoration :
    ∃ beforeRule : Prop → Prop, ¬beforeRule True ∧
      ∀ known, beforeRule known ↔ afterAdjustment «ulla-bar-yishmael» known := by
  refine ⟨fun known => ¬known, fun h => h trivial, ?_⟩
  intro known
  simp [afterAdjustment, strict, «ulla-bar-yishmael», «rabbi-shimon-b-lakish»]

end Talmud.PublicAtonement
