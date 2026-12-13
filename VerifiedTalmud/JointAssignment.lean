import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 29a:20. Rav Yosef’s teaching excludes both two participants per offering and two offerings per participant in the cited case.
MODEL: A complete simultaneous assignment uses distinct participants and distinct offerings. Analyze the resulting capacity bounds only.
-/
namespace Talmud.JointAssignment
open Catalog

def test (v : Person) (people offerings tasks : Nat) := v=«rav-yosef-b-chiyya» ∧ tasks≤people ∧ tasks≤offerings

theorem capacity (p o t : Nat) :
    (test «rav-yosef-b-chiyya» p o t ∧ ¬test «rav-yosef-b-chiyya» p o (t+1)) ↔ t=min p o := by
  simp [test] at * <;> omega

theorem shortage (p o t k : Nat) (h : test «rav-yosef-b-chiyya» p o t) :
    test «rav-yosef-b-chiyya» p o (t+k) ↔ k≤min (p-t) (o-t) := by
  simp [test] at * <;> omega

end Talmud.JointAssignment
