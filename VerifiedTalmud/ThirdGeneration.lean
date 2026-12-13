import VerifiedTalmud.Catalog

namespace Talmud.ThirdGeneration
open Catalog

/- SOURCE: Jerusalem Yevamot 8:2:6, Benjamin's plan and
Rabbi Akiva's correction, reported by Rabbi Yehuda. Benjamin
proposes a convert for his son. Rabbi Akiva requires the
daughter of a convert so that the grandson is third on both
sides.

MODELING: use generation one for a convert. Count the two
paths separately. Benjamin's concrete proposal supplies no
general paternal-only rule. The model extends the "both sides"
test arithmetically, without applying it to any other population
or deciding how generation numbers are transmitted at later
marriages. -/
structure Paths where
  father : Nat
  mother : Nat

def proposal (reporter subject : Person) (p : Paths) :=
  reporter = «rabbi-yehudah-b-ilai» ∧ subject = «benjamin-egyptian-convert» ∧
  p.father = 2 ∧ p.mother = 1

def bothSides (teacher : Person) (p : Paths) :=
  teacher = Person.akiva ∧ 3 ≤ p.father + 1 ∧ 3 ≤ p.mother + 1

theorem discrepancy (p : Paths)
    (h : proposal «rabbi-yehudah-b-ilai» «benjamin-egyptian-convert» p) :
    p.father + 1 = 3 ∧ p.mother + 1 = 2 ∧ ¬ bothSides Person.akiva p := by
  simp [h.2.2.1,h.2.2.2,bothSides]

theorem both_parents (p : Paths) :
    bothSides Person.akiva p ↔ 2 ≤ min p.father p.mother := by
  simp [bothSides]
  omega

theorem repair (p : Paths) (extra : Nat)
    (h : proposal «rabbi-yehudah-b-ilai» «benjamin-egyptian-convert» p) :
    bothSides Person.akiva {p with mother := p.mother + extra} ↔ 1 ≤ extra := by
  simp [bothSides,h.2.2.1,h.2.2.2]
  omega

theorem paternal_change_insufficient (p : Paths)
    (h : proposal «rabbi-yehudah-b-ilai» «benjamin-egyptian-convert» p) :
    ∀ extra, ¬ bothSides Person.akiva {p with father := p.father + extra} := by
  simp [bothSides,h.2.2.2]

theorem no_one_path_rule :
    ¬ ∃ rule : Nat → Prop, ∀ p, rule p.father ↔ bothSides Person.akiva p := by
  rintro ⟨rule,h⟩
  have a := h ⟨2,1⟩
  have b := h ⟨2,2⟩
  simp [bothSides] at a b
  contradiction

theorem minimum_changes (p : Paths) (budget : Nat) :
    (∃ x y, x+y ≤ budget ∧ bothSides Person.akiva ⟨p.father+x,p.mother+y⟩) ↔
      (2-p.father) + (2-p.mother) ≤ budget := by
  constructor
  · rintro ⟨x,y,h,a⟩
    simp [bothSides] at a
    omega
  · intro h
    exact ⟨2-p.father,2-p.mother,h,rfl,by dsimp; omega,by dsimp; omega⟩

end Talmud.ThirdGeneration
