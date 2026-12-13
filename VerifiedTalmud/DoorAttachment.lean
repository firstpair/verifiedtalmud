import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:10:3. Jeremiah infers Judah's practice. Yannai, father-in-law of Immi, adds a condition to attachment.
MODEL: Compare only the attachment requirements for the dragged door bolt, outside the Temple.
-/
namespace Talmud.DoorAttachment
open Catalog

def passes (v : Person) (tied secure : Prop) :=
  tied ∧ (v = «rebbi-yannai-the-father-in-law-of-rebbi-immi» → secure)

theorem difference (t s : Prop) :
    (passes «rabbi-yirmeyah» t s ∧ ¬ passes «rebbi-yannai-the-father-in-law-of-rebbi-immi» t s)
      ↔ t ∧ ¬ s := by
  simp [passes, «rabbi-yirmeyah», «rebbi-yannai-the-father-in-law-of-rebbi-immi»]
  grind

theorem observation (hanging : Prop) :
    (∃ s, ¬ hanging ∧ passes «rebbi-yannai-the-father-in-law-of-rebbi-immi» True s) ↔
     (∃ s, ¬ hanging ∧ ¬ passes «rebbi-yannai-the-father-in-law-of-rebbi-immi» True s) := by
  constructor
  · rintro ⟨_,h,_⟩; exact ⟨False,h,by simp [passes]⟩
  · rintro ⟨_,h,_⟩; exact ⟨True,h,by simp [passes]⟩

end Talmud.DoorAttachment
