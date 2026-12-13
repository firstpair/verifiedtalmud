import VerifiedTalmud.Catalog

namespace Talmud.FieldFind
open Catalog

/- SOURCE: Jerusalem Ketubot 4:6:1,3.
MODELING: Preserve Zakkai's two possible classifications of a
field-related find. Assume the father takes ordinary finds while
produce remains hers in this comparison. No decision is attributed
to the questioner. -/

def father (asker : Person) (ordinary disputed : Nat) (asFind : Bool) (total : Nat) :=
  asker = «rebbi-zakkai-of-alexandria» ∧
    total = ordinary + if asFind then disputed else 0

theorem difference (o d x y : Nat)
    (h : father «rebbi-zakkai-of-alexandria» o d true x)
    (k : father «rebbi-zakkai-of-alexandria» o d false y) :
    x-y = d := by
  simp [father] at h k
  omega

theorem observable (o d : Nat) :
    (∀ a b t, father «rebbi-zakkai-of-alexandria» o d a t →
      father «rebbi-zakkai-of-alexandria» o d b t → a = b) ↔ 0 < d := by
  constructor
  · intro k
    have h := k true false o
    simp [father] at h
    omega
  · intro h a b t
    cases a <;> cases b <;> simp [father] <;> omega

theorem unknownBaseline (d total : Nat) :
    (∃ o p, father «rebbi-zakkai-of-alexandria» o d true total ∧
      father «rebbi-zakkai-of-alexandria» p d false total) ↔ d ≤ total := by
  constructor
  · rintro ⟨_,_,a,_⟩
    simp [father] at a
    omega
  · intro h
    exact ⟨total-d,total,by simp [father]; omega⟩

end Talmud.FieldFind
