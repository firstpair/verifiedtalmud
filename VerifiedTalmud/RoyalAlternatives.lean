import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22a:15. Rav Shemen bar Abba contrasts permission for David’s seclusion with refusal to allow divorce.
MODEL: Explore the severity inference conditional on a common permission threshold. Numerical ranks express order only.
-/
namespace Talmud.RoyalAlternatives
open Catalog

def test (v : Person) (king : Person) (seclusion divorce threshold : Nat) := v=«rav-shemen-bar-abba» ∧ king=«king-david» ∧ seclusion≤threshold ∧ ¬divorce≤threshold

theorem criterion (s d : Nat) :
    (∃ t, test «rav-shemen-bar-abba» «king-david» s d t) ↔ s<d := by
  constructor
  · rintro ⟨t,_,_,h,k⟩
    omega
  · intro h
    exact ⟨s,rfl,rfl,by omega⟩

theorem boundary (s d t : Nat) (h : test «rav-shemen-bar-abba» «king-david» s d t) :
    ¬test «rav-shemen-bar-abba» «king-david» s d (t+1) ↔ d=t+1 := by
  simp [test,«rav-shemen-bar-abba»,«king-david»] at * <;> grind

end Talmud.RoyalAlternatives
