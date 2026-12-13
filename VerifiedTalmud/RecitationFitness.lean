import VerifiedTalmud.Catalog

namespace Talmud.RecitationFitness
open Catalog

/- SOURCE: Jerusalem Yevamot 12:4:1–5. The recitation distinction
of Samuel bar Rav Isaac, Ishmael's question to Rabbi about the different
age rules, and the attribution to Meir via Isaac son of Hiyya and Jonah.
MODELING: The variables describe eligibility for the prescribed words.
No diagnosis or inference about particular people. Keep a prospective
objection separate from the status of a completed act. -/

structure Speech where
  canSay : Prop
  didSay : Prop
  coherent : didSay → canSay

def passes (teacher : Person) (s : Speech) :=
  teacher = «rabbi-shmuel-b-yitzhak» ∧ (s.didSay ∨ s.canSay)

theorem capacity (s : Speech) :
    passes «rabbi-shmuel-b-yitzhak» s ↔ s.canSay := by
  exact ⟨fun h => h.2.elim s.coherent id,fun h => ⟨rfl,.inr h⟩⟩

theorem silence (s : Speech) (h : ¬ s.didSay) :
    ¬ passes «rabbi-shmuel-b-yitzhak» s ↔ ¬ s.canSay := by
  simp [passes,h]

theorem actionAloneFails :
    ¬ ∃ f : Prop → Prop, ∀ s, f s.didSay ↔ passes «rabbi-shmuel-b-yitzhak» s := by
  rintro ⟨f,k⟩
  let yes : Speech := ⟨True,False,False.elim⟩
  let no : Speech := ⟨False,False,id⟩
  have same : f False := (k yes).mpr ((capacity yes).mpr trivial)
  exact (capacity no).mp ((k no).mp same)

def both (p : Person) (a b : Speech) := passes p a ∧ passes p b

theorem joint (a b : Speech) :
    ¬ both «rabbi-shmuel-b-yitzhak» a b ↔ ¬ a.canSay ∨ ¬ b.canSay := by
  simp only [both, capacity]
  grind

structure Ages where
  maleAdult : Prop
  femaleAdult : Prop

-- Is age alone fatal to an act already performed? Where the woman
-- should repeat it, consider the explicit case of no repetition.
def ageScreen (asker teacher : Person) (a : Ages) :=
  asker = «rabbi-yishmael-b-yose» ∧ teacher = rabi ∧ a.maleAdult

def objection (via reporter authority : Person) (a : Ages) :=
  via = «rebbi-isaac-b-rebbi-hiyya» ∧ reporter = «rabbi-yonah» ∧
  authority = «rabbi-meir» ∧ ¬ a.femaleAdult

theorem asymmetry (a : Ages) :
    (ageScreen «rabbi-yishmael-b-yose» rabi a ∧
      ¬ ageScreen «rabbi-yishmael-b-yose» rabi ⟨a.femaleAdult,a.maleAdult⟩) ↔
    a.maleAdult ∧ ¬ a.femaleAdult := by
  simp [ageScreen]

theorem prospective (a : Ages) :
    (ageScreen «rabbi-yishmael-b-yose» rabi a ∧
      objection «rebbi-isaac-b-rebbi-hiyya» «rabbi-yonah» «rabbi-meir» a) ↔
    a.maleAdult ∧ ¬ a.femaleAdult := by
  simp [ageScreen,objection]

theorem twoScreens (a : Ages) (x y : Speech) :
    (ageScreen «rabbi-yishmael-b-yose» rabi a ∧ both «rabbi-shmuel-b-yitzhak» x y ∧
      objection «rebbi-isaac-b-rebbi-hiyya» «rabbi-yonah» «rabbi-meir» a) ↔
    a.maleAdult ∧ ¬ a.femaleAdult ∧ x.canSay ∧ y.canSay := by
  simp only [ageScreen,both,capacity,objection,eq_self,true_and]
  grind

end Talmud.RecitationFitness
