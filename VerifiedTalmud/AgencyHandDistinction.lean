import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 96a:21-23. Rav Ilish puts the question under both agency views and Rava favors the independent hand rationale.
MODEL: Within the historical ownership argument let a mark equivalent ordinary agency, c satisfaction of a proposed eligibility condition and h the hand rationale. Model two separate paths to exemption e without deciding the wider agency dispute.
-/
namespace Talmud.AgencyHandDistinction
open Catalog

def test (v w : Person) (a c h e : Prop) := v=«rav-ilish» ∧ w=«rava» ∧ ((e ↔ (a ∧ c) ∨ h))

theorem criterion (c h e : Prop) :
    test «rav-ilish» «rava» True c h e ∧ test «rav-ilish» «rava» False c h e ↔ (e ↔ h) ∧ (c → h) := by
  simp [test,«rav-ilish»,«rava»] at * <;> grind

theorem boundary (a c : Prop) :
    test «rav-ilish» «rava» a c True True ∧ test «rav-ilish» «rava» a c False False ↔ ¬a ∨ ¬c := by
  simp [test,«rav-ilish»,«rava»] at * <;> grind

end Talmud.AgencyHandDistinction
