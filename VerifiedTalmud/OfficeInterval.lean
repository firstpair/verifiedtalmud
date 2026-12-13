import VerifiedTalmud.Catalog

namespace Talmud.OfficeInterval
open Catalog
set_option autoImplicit false

/-! SOURCE Horayot 11a:7–11. MODELING keep the questions separate.
No resolution of an open dilemma is supplied. -/
structure Change where
  office : Prop
  differentEnd : Prop
  everIneligible : Prop

def combine (strict : Prop) (c : Change) :=
  ¬c.differentEnd ∧ ¬c.everIneligible ∧ ¬(strict ∧ c.office)

def inquiry (asker respondent : Person) (c : Change) :=
  asker = «rava» ∧ respondent = «rav-nachman-b-yaakov» ∧
  c.office ∧ ¬c.differentEnd ∧ ¬c.everIneligible

theorem exact_case (c : Change) :
    (combine False c ∧ ¬combine True c) ↔
      inquiry «rava» «rav-nachman-b-yaakov» c := by
  simp [combine,inquiry]
  grind

theorem no_decision (c : Change) (h : inquiry «rava» «rav-nachman-b-yaakov» c)
    (decideByOffice : Prop) : combine decideByOffice c ↔ ¬decideByOffice := by
  unfold inquiry at h
  unfold combine
  grind

theorem ineligibility_cannot_separate (c : Change) (h : c.everIneligible) (a b : Prop) :
    combine a c ↔ combine b c := by simp [combine,h]

def doubt (asker respondent : Person) (statusChanged offeringChanged : Prop) :=
  asker = «rav-zera» ∧ respondent = «rav-sheshet» ∧ statusChanged ∧ ¬offeringChanged

theorem second_test (changed kind : Prop) (k : kind → changed) :
    ((¬changed ↔ ¬kind) ↔ ¬doubt «rav-zera» «rav-sheshet» changed kind) := by
  simp [doubt]
  grind

end Talmud.OfficeInterval
