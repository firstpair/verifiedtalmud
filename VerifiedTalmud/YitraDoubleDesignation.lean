import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:3:4. Samuel bar Naḥman reconciles the two labels for Yitra through conversion.
MODEL: Treat both labels as descriptions at distinct times, with the new designation applying from conversion. No chronology of the written sources inferred.
-/
namespace Talmud.YitraDoubleDesignation
open Catalog

def test (v : Person) (earlier later change : Nat) := v=«rabbi-shmuel-b-nahmani» ∧ earlier<change ∧ change≤later

theorem criterion (e l : Nat) :
    (∃ c, test «rabbi-shmuel-b-nahmani» e l c) ↔ e<l := by
  constructor
  · rintro ⟨c,_,h,k⟩
    omega
  · intro h
    exact ⟨l,rfl,by omega⟩

theorem boundary (e l c : Nat) (_h : test «rabbi-shmuel-b-nahmani» e l c) :
    test «rabbi-shmuel-b-nahmani» e l (c+1) ∨ c=l := by
  simp [test] at * <;> grind

end Talmud.YitraDoubleDesignation
