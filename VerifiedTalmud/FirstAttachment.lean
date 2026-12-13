import VerifiedTalmud.Catalog

namespace Talmud.FirstAttachment
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:6:1–2.
MODELING: Yose favors the first attachment over the higher rank in the quoted overlapping case. Assign larger numbers to more stringent ranks and assume one distinct earlier attachment. -/

def firstAttachment (p : Person) (first : Nat) (chosen : Nat) := p=«rabbi-yose-b-chalafta» ∧ (chosen=first)

theorem criterion (first : Nat) (second : Nat) (chosen : Nat) (h : firstAttachment «rabbi-yose-b-chalafta» first chosen) : chosen≠max first second ↔ first<second := by
  unfold firstAttachment at *
  grind

theorem consequence (first : Nat) (second : Nat) (chosen : Nat) : firstAttachment «rabbi-yose-b-chalafta» first chosen ∧ firstAttachment «rabbi-yose-b-chalafta» second chosen ↔ first=second ∧ chosen=first := by
  unfold firstAttachment at *
  grind

end Talmud.FirstAttachment
