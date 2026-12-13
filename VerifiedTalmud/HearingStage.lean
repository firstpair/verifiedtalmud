import VerifiedTalmud.Catalog

namespace Talmud.HearingStage
open Catalog

/- SOURCE: Jerusalem Sanhedrin 1:1:26–28.
MODELING: In the two-party case with an intimidating litigant, distinguish
the ability to withdraw on that ground from the ability to suggest
settlement. Assume knowledge of the direction of judgment arises
no earlier than the hearing. The text separately addresses a bystander. -/

def compromise (sage : Person) (heard known : Prop) :=
  sage = «rabbi-shimon-b-menasya» ∧ (¬ heard ∨ ¬ known)
def withdraw (sage : Person) (heard : Prop) :=
  sage = «rebbi-jehudah-b-laqish» ∧ ¬ heard

theorem difference (heard known : Prop) :
    (compromise «rabbi-shimon-b-menasya» heard known ∧
      ¬ withdraw «rebbi-jehudah-b-laqish» heard) ↔ heard ∧ ¬ known := by
  simp [compromise,withdraw]
  grind

theorem recover (heard known : Prop) (h : known → heard) :
    (¬ withdraw «rebbi-jehudah-b-laqish» heard ↔ heard) ∧
    (¬ compromise «rabbi-shimon-b-menasya» heard known ↔ known) := by
  simp [withdraw,compromise]
  grind

theorem times (hearing resolution : Nat) :
    (∃ t, compromise «rabbi-shimon-b-menasya» (hearing ≤ t) (resolution ≤ t) ∧
      ¬ withdraw «rebbi-jehudah-b-laqish» (hearing ≤ t)) ↔ hearing < resolution := by
  simp only [difference]
  constructor
  · rintro ⟨_,h⟩
    omega
  · intro h
    exact ⟨hearing,by omega⟩

theorem cannotMerge :
    ¬ ∃ rule : Prop → Prop, ∀ heard known : Prop, (known → heard) →
      (rule (withdraw «rebbi-jehudah-b-laqish» heard) ↔
        compromise «rabbi-shimon-b-menasya» heard known) := by
  rintro ⟨_,h⟩
  have a := h True False False.elim
  have b := h True True id
  have := a.symm.trans b
  simp [compromise] at this

def speak (sage : Person) (sees submits : Prop) :=
  sage = «rabbi-yehoshua-b-korha» ∧ (sees → submits)

theorem differentRoles (heard known : Prop) :
    (∃ submits, speak «rabbi-yehoshua-b-korha» True submits ∧
        ¬ withdraw «rebbi-jehudah-b-laqish» heard ∧
        compromise «rabbi-shimon-b-menasya» heard known) ↔ heard ∧ ¬ known := by
  constructor
  · rintro ⟨_,_,w,c⟩
    exact (difference heard known).mp ⟨c,w⟩
  · intro h
    obtain ⟨c,w⟩ := (difference heard known).mpr h
    exact ⟨True,⟨rfl,id⟩,w,c⟩

end Talmud.HearingStage
