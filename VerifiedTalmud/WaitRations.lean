import VerifiedTalmud.Catalog

namespace Talmud.WaitRations
open Catalog
set_option autoImplicit false

def ration (p : Person) (sacred common : Nat) :=
  if p = «rabbi-tarfon» then common = 0 else sacred = common

theorem simultaneous (a b : Nat) :
    ration «rabbi-tarfon» a b ∧ ration «rabbi-akiva» a b ↔ a+b = 0 := by
  simp [ration,show «rabbi-akiva» ≠ «rabbi-tarfon» by decide]
  omega

theorem possible (n : Nat) :
    (∃ a b, ration «rabbi-akiva» a b ∧ a+b=n) ↔ n%2=0 := by
  constructor
  · rintro ⟨a,b,h,e⟩
    simp [ration,show «rabbi-akiva» ≠ «rabbi-tarfon» by decide] at h
    omega
  · intro h
    refine ⟨n/2,n/2,?_,by omega⟩
    simp [ration,show «rabbi-akiva» ≠ «rabbi-tarfon» by decide]

end Talmud.WaitRations
