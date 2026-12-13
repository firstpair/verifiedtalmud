import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 66b:10-12. Rabbi Yannai reads the priest of those days as one later found disqualified.
MODEL: Use recognition time rather than onset of the underlying status. Assess only the retrospective defense for earlier service.
-/
namespace Talmud.PriestChronology
open Catalog

def test (v : Person) (recognized service discovery : Nat) := v=«rabbi-yannai» ∧ recognized≤service ∧ service<discovery

theorem window (r d : Nat) :
    (∃ s, test «rabbi-yannai» r s d) ↔ r<d := by
  constructor
  · rintro ⟨s,h⟩; simp [test] at h; omega
  · intro h; exact ⟨r,by simp [test,h]⟩

theorem delay (r s d k : Nat) (h : test «rabbi-yannai» r s d) :
    ¬test «rabbi-yannai» r (s+k) d ↔ d-s≤k := by
  simp [test] at * <;> omega

end Talmud.PriestChronology
