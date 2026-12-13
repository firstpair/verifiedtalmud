import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 32b:11. Ḥiyya bar Yosef reports an exception for indispensable clearing. The ensuing examples invoke quality.
MODEL: Compare inability to bake anything with inability to reach the desired quality. Use achievable scores before and after clearing and a positive target.
-/
namespace Talmud.OvenBakingNecessity
open Catalog

def test (v : Person) (target before after : Nat) := v=«rav-hiyya-b-yosef» ∧ before<target ∧ target≤after

theorem criterion (t b a : Nat) (_h : 0<t) :
    test «rav-hiyya-b-yosef» t b a ∧ ¬test «rav-hiyya-b-yosef» 1 b a ↔ 0<b ∧ b<t ∧ t≤a := by
  simp [test] at * <;> grind

theorem boundary (b a : Nat) :
    (∃ t, test «rav-hiyya-b-yosef» t b a) ↔ b<a := by
  constructor
  · rintro ⟨t,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨b+1,by simp [test] <;> omega⟩

end Talmud.OvenBakingNecessity
