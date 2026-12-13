import VerifiedTalmud.Catalog

namespace Talmud.ToolPurpose
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:4:1.
MODELING: Take explicit exclusions as fixed and focus on the dispute about moving eligible implements without need. The count models separate proposed movements, each in exactly one of three categories. -/

def count (p : Option Person) (needed optional : Nat) :=
  if p=some «rabbi-nehemiyah» then needed else needed+optional

theorem difference (n o : Nat) :
    count none n o - count (some «rabbi-nehemiyah») n o=o := by
  simp [count]

theorem recover (a b c x y z : Nat) (h : a+b+c=x+y+z)
    (k : count none a b = count none x y)
    (l : count (some «rabbi-nehemiyah») a b = count (some «rabbi-nehemiyah») x y) :
    a=x ∧ b=y ∧ c=z := by
  simp [count] at k l
  omega

theorem range (n a b : Nat) :
    (∃ x y, x+y≤n ∧ count none x y=a ∧ count (some «rabbi-nehemiyah») x y=b) ↔
    b≤a ∧ a≤n := by
  constructor
  · rintro ⟨x,y,h⟩
    simp [count] at h
    omega
  · intro h
    exact ⟨b,a-b,by simp [count]; omega⟩

end Talmud.ToolPurpose
