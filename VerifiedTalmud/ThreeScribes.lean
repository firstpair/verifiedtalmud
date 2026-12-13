import VerifiedTalmud.Catalog

namespace Talmud.ThreeScribes
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:8:1.
MODELING: Under Judah, count entries per argument in the two specialized records and the combined one. Assume one entry for each argument assigned to each scribe. Compare redundancy without resolving the anonymous division of tasks. -/

def records (p : Person) (x y a b both : Nat) :=
  p=«rabbi-yehudah-b-ilai» ∧ a=x ∧ b=y ∧ both=x+y

theorem total (x y a b c : Nat) (h : records «rabbi-yehudah-b-ilai» x y a b c) :
    a+b+c=2*(x+y) ∧ c=a+b := by
  simp [records] at h
  omega

theorem recover (x y a b c : Nat) (h : records «rabbi-yehudah-b-ilai» x y a b c) :
    c-a=y ∧ c-b=x := by
  simp [records] at h
  omega

theorem compatible (a b c : Nat) :
    (∃ x y, records «rabbi-yehudah-b-ilai» x y a b c) ↔ c=a+b := by
  constructor
  · rintro ⟨x,y,h⟩
    exact (total x y a b c h).2
  · intro h
    exact ⟨a,b,rfl,rfl,rfl,h⟩

end Talmud.ThreeScribes
