import VerifiedTalmud.Catalog

namespace Talmud.LectureThirds
open Catalog

/- SOURCE: Sanhedrin 38b:22.
MODELING: Yohanan on Meir’s lecture using equal units. Separately compare the reported fox-parable corpus, assuming the surviving three are a subset. -/

def lecture (p : Person) (law : Nat) (narrative : Nat) (parables : Nat) (total : Nat) := p=«rabbi-meir» ∧ law=narrative ∧ narrative=parables ∧ total=law+narrative+parables

def corpus (p : Person) (lost : Nat) := p=«rabbi-yochanan-b-napacha» ∧ lost+3=300

theorem lectureReconstruction (law : Nat) (narrative : Nat) (parables : Nat) (total : Nat) : lecture «rabbi-meir» law narrative parables total → total=3*law ∧ total=3*parables := by
  unfold lecture at *
  grind

theorem survivalProportion (lost : Nat) : corpus «rabbi-yochanan-b-napacha» lost → lost=297 ∧ lost=99*3 := by
  unfold corpus at *
  grind

end Talmud.LectureThirds
