import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 39a:6-7. The lot’s hand determines the prompter while Rabbi Yishmael dispenses with saying sin offering.
MODEL: Compare the shorter minimum with the full formula, assuming the right-hand prompter is the deputy and the other the head of the family. Extra wording is not treated as prohibited.
-/
namespace Talmud.LotteryAnnouncementIndependence
open Catalog

def test (v : Person) (s r d l f : Prop) := v=«rabbi-yishmael-b-elisha» ∧ ((r ↔ d) ∧ l ∧ (¬s → f))

theorem criterion (r d l f : Prop) :
    test «rabbi-yishmael-b-elisha» True r d l f ∧ ¬test «rabbi-yishmael-b-elisha» False r d l f ↔ (r ↔ d) ∧ l ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (s r d l f : Prop) (h : test «rabbi-yishmael-b-elisha» s r d l f) :
    test «rabbi-yishmael-b-elisha» s (¬r) (¬d) l f ∧ ¬test «rabbi-yishmael-b-elisha» s (¬r) d l f := by
  simp [test] at * <;> grind

end Talmud.LotteryAnnouncementIndependence
