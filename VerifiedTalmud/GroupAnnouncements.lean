import VerifiedTalmud.Catalog

namespace Talmud.GroupAnnouncements
open Catalog
set_option autoImplicit false

def coverage (speaker : Person) (a b c : Nat) :=
  speaker = «moses» ∧ a+b+c = 40

theorem bound (a b c : Nat) (h : coverage «moses» a b c) :
    14 ≤ a ∨ 14 ≤ b ∨ 14 ≤ c := by
  unfold coverage at h
  omega

theorem sharp :
    ∃ a b c, coverage «moses» a b c ∧ a ≤ 14 ∧ b ≤ 14 ∧ c ≤ 14 := by
  exact ⟨13,13,14,⟨rfl,rfl⟩,by decide,by decide,by decide⟩

end Talmud.GroupAnnouncements
