import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 14b:2-3. Rabbi Yoḥanan explains how Rabbi Yose combines the loaves for shared intent but separates them for intent directed at only one.
MODEL: Fix one olive in positive integral subdivisions. Select the portion from one loaf and the remainder from the other.
-/
namespace Talmud.JoinedLoaves
open Catalog

def test (v : Person) (part total : Nat) := v=«rabbi-yose-b-chalafta» ∧ 0<part ∧ part≤total

theorem both (p t : Nat) :
    test «rabbi-yose-b-chalafta» p t ∧ test «rabbi-yose-b-chalafta» (t-p) t ↔ 0<p ∧ p<t := by
  simp [test] at * <;> omega

theorem resolution (t : Nat) :
    (∃ p, test «rabbi-yose-b-chalafta» p t ∧ test «rabbi-yose-b-chalafta» (t-p) t) ↔ t≥2 := by
  constructor
  · rintro ⟨p,h,k⟩; unfold test at h k; omega
  · intro h; exact ⟨1,by simp [test]; omega,by simp [test]; omega⟩

end Talmud.JoinedLoaves
