import VerifiedTalmud.Catalog

/-! Berakhot 31b:20–22, in Rabbi Elazar's interpretation.
Distinguish what the child rules from whether he should issue a ruling
there. No outcome of the proposed punishment is assumed. -/
namespace Talmud.SamuelRuling
open Catalog

inductive Step where | firstAct | reception | later
  deriving DecidableEq
open Step

def requiresPriest (teacher : Person) (s : Step) :=
  teacher = «samuel-(prophet)» ∧ s ≠ firstAct

def allowed (teacher : Person) (s : Step) (priest : Prop) :=
  requiresPriest teacher s → priest

theorem lay_scope (s : Step) :
    allowed «samuel-(prophet)» s False ↔ s = firstAct := by
  simp [allowed,requiresPriest]

theorem difference (s : Step) (priest : Prop) :
    (allowed «samuel-(prophet)» s priest ∧ ¬ priest) ↔ s = firstAct ∧ ¬ priest := by
  simp only [allowed,requiresPriest]
  grind

theorem no_uniform_rule :
    ¬ ∃ f : Prop → Prop, ∀ s p, f p ↔ allowed «samuel-(prophet)» s p := by
  rintro ⟨f,h⟩
  have a := (h firstAct False).mpr ((lay_scope _).mpr rfl)
  have b := (lay_scope _).mp ((h reception False).mp a)
  cases b

def objection (student master : Person) (issued present : Prop) :=
  student = «samuel-(prophet)» ∧ master = «eli» ∧ issued ∧ present

theorem consistent :
    allowed «samuel-(prophet)» firstAct False ∧
    objection «samuel-(prophet)» «eli» True True :=
  ⟨(lay_scope _).mpr rfl,rfl,rfl,trivial,trivial⟩

theorem separate_questions :
    ¬ ∃ f : Prop → Prop, ∀ present : Prop,
    (f (allowed «samuel-(prophet)» firstAct False) ↔
     objection «samuel-(prophet)» «eli» True present) := by
  rintro ⟨f,h⟩
  exact ((h False).mp ((h True).mpr consistent.2)).2.2.2

-- Hannah's reported answer singles out this child. Compare with a
-- hypothetical rule that accepts any child above a given rank.
def thisChild (mother child : Person) :=
  mother = «hannah» ∧ child = «samuel-(prophet)»

theorem irreplaceable (rank : Person → Nat) (other : Person)
    (greater : rank «samuel-(prophet)» < rank other) :
    thisChild «hannah» «samuel-(prophet)» ∧ ¬ thisChild «hannah» other := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  rintro ⟨_,rfl⟩
  omega

theorem no_cutoff (rank : Person → Nat) (other : Person)
    (greater : rank «samuel-(prophet)» < rank other) :
    ¬ ∃ n, ∀ p, thisChild «hannah» p ↔ n ≤ rank p := by
  rintro ⟨n,h⟩
  obtain ⟨yes,no⟩ := irreplaceable rank other greater
  have low := (h _).mp yes
  exact no ((h _).mpr (by omega))

theorem identity_test (rank : Person → Nat) :
    (∃ n, ∀ p, thisChild «hannah» p ↔ n ≤ rank p) ↔
    (∀ p, p ≠ «samuel-(prophet)» → rank p < rank «samuel-(prophet)») := by
  constructor
  · rintro ⟨n,h⟩ p ne
    have a := (h «samuel-(prophet)»).mp ⟨rfl,rfl⟩
    have b : ¬ n ≤ rank p := fun q => ne ((h p).mpr q).2
    omega
  · intro top
    refine ⟨rank «samuel-(prophet)»,fun p => ?_⟩
    by_cases e : p = «samuel-(prophet)»
    · simp [thisChild,e]
    · have x := top p e
      simp [thisChild,e]
      <;> omega

end Talmud.SamuelRuling
