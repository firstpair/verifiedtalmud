import VerifiedTalmud.Catalog

namespace Talmud.IllemService
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:10:5–6.
MODELING: Separate actual temporary service from later eligibility. Yoḥanan’s after-the-fact statement concerns the substitute if he acts again. The king’s answer does not explicitly decide ownership. The adjacent Qimhit account names Simeon explicitly. Its service count distinguishes two sons on one day from seven across the narrative. The sons are indexed 0 through 6 with 0 assigned to Simeon. -/

def episode (substitute : Person) (served retained : Prop) :=
  substitute = «ben-illem» ∧ served ∧ ¬ retained
def rule (teacher : Person) (eligible acts valid : Prop) :=
  teacher = «rabbi-yochanan-b-napacha» ∧ ¬ eligible ∧ (acts → valid)

theorem notPermanent (s r : Prop) (h : episode «ben-illem» s r) :
    ¬ (s → r) ∧ ¬ (¬ r → ¬ s) := by
  exact ⟨fun imp => h.2.2 (imp h.2.1),fun imp => imp h.2.2 h.2.1⟩

theorem subsequent {eligible acts valid : Prop}
    (h : rule «rabbi-yochanan-b-napacha» eligible acts valid) (a : acts) :
    valid ∧ ¬ (valid → eligible) := by
  have v := h.2.2 a
  exact ⟨v,fun imp => h.2.1 (imp v)⟩

theorem independent {s r : Prop} (h : episode «ben-illem» s r) :
    rule «rabbi-yochanan-b-napacha» r True True ∧
    rule «rabbi-yochanan-b-napacha» r False False := by
  exact ⟨⟨rfl,h.2.2,id⟩,⟨rfl,h.2.2,id⟩⟩


def household (mother first : Person) (served : Nat → Nat → Prop) (day : Nat) :=
  mother = «kimchit» ∧ first = «simeon-b-qimhit» ∧
  served 0 day ∧ served 1 day ∧ ∀ son, son < 7 → ∃ date, served son date

theorem differentScopes {s d} (h : household «kimchit» «simeon-b-qimhit» s d) :
    ¬ (∀ i j, s i d → s j d → i = j) ∧
    (∀ i, 2 ≤ i → i < 7 → ¬ s i d → ∃ e, e ≠ d ∧ s i e) := by
  constructor
  · intro one
    exact Nat.zero_ne_one (one 0 1 h.2.2.1 h.2.2.2.1)
  · intro i _ hi absent
    obtain ⟨e,hits⟩ := h.2.2.2.2 i hi
    exact ⟨e,fun eq => absent (eq ▸ hits),hits⟩

theorem needNotCoincide : ∃ s d, household «kimchit» «simeon-b-qimhit» s d ∧
    ¬ ∃ e, ∀ i, i < 7 → s i e := by
  refine ⟨fun i e => i/2 = e,0,⟨rfl,rfl,rfl,rfl,fun i _ => ⟨i/2,rfl⟩⟩,?_⟩
  rintro ⟨e,all⟩
  have x := all 0 (by decide)
  have y := all 2 (by decide)
  omega

end Talmud.IllemService
