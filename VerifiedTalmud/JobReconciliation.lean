import VerifiedTalmud.Catalog

namespace Talmud.JobReconciliation
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 5:6:2.
MODELING: Formalize the Jerusalem discussion’s resolution as a distinction between the existence of Job and the occurrence of his sufferings. Interpret era statements only as claims within the discussion. -/

def era (via source subject elder : Person) (lived : Prop) :=
  via = «rabbi-shimon-b-lakish» ∧ source = «bar-kappara» ∧ subject = «job-of-uz» ∧
  elder = «abraham» ∧ lived
def denial (p subject : Person) (literal lived suffered : Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ subject = «job-of-uz» ∧
    ((literal ∧ ¬ lived) ∨ (¬ literal ∧ ¬ suffered))

theorem resolution (l s t : Prop)
    (a : era «rabbi-shimon-b-lakish» «bar-kappara» «job-of-uz» «abraham» l) :
    denial «rabbi-shimon-b-lakish» «job-of-uz» t l s ↔ ¬ t ∧ ¬ s := by
  have e := a.2.2.2.2
  simp [denial,e]

theorem notBiography (s : Prop) :
    (∃ t l, era «rabbi-shimon-b-lakish» «bar-kappara» «job-of-uz» «abraham» l ∧
      denial «rabbi-shimon-b-lakish» «job-of-uz» t l s) ↔ ¬ s := by
  constructor
  · rintro ⟨t,l,a,d⟩
    exact ((resolution _ _ _ a).mp d).2
  · exact fun h => ⟨False,True,⟨rfl,rfl,rfl,rfl,trivial⟩,⟨rfl,rfl,Or.inr ⟨id,h⟩⟩⟩

def returnee (p subject : Person) (returned israel : Prop) :=
  subject = «job-of-uz» ∧ returned ∧
    (p = «rabbi-yehoshua-b-levi» ∨ p = «rabbi-yochanan-b-napacha» ∧ israel)

theorem stronger (r i : Prop) :
    (returnee «rabbi-yehoshua-b-levi» «job-of-uz» r i ∧
      ¬ returnee «rabbi-yochanan-b-napacha» «job-of-uz» r i) ↔ r ∧ ¬ i := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  simp [returnee,ne]
  <;> grind

end Talmud.JobReconciliation
