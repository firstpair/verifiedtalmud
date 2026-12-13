import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:1:8.
MODEL: The name map need not be injective. Derive separation of the
two namesakes from their parentage, not from unequal catalog keys.
Count the sons attributed to Michal by upbringing only once. No claim
about children outside the family groups treated in this episode.
-/

namespace Talmud.TwoMephibosheths
open Catalog

/-- If two names refer to one person, functional fatherhood must
    give the same referent for both reported fathers. -/
theorem distinctNamesakes {α : Type} (denotes : Person → α) (father : α → α)
    (first : father (denotes «mefiboshet-son-of-saul») = denotes «king-saul»)
    (second : father (denotes «mefiboshet») = denotes «jonathan1»)
    (distinct : denotes «king-saul» ≠ denotes «jonathan1») :
    denotes «mefiboshet-son-of-saul» ≠ denotes «mefiboshet» := by
  intro same
  exact distinct (first.symm.trans ((congrArg father same).trans second))

theorem commonAncestor {α : Type} (denotes : Person → α) (father : α → α)
    (first : father (denotes «mefiboshet-son-of-saul») = denotes «king-saul»)
    (second : father (denotes «mefiboshet») = denotes «jonathan1»)
    (lineage : father (denotes «jonathan1») = denotes «king-saul») :
    father (denotes «mefiboshet-son-of-saul») = father (father (denotes «mefiboshet»)) := by
  rw [first,second,lineage]

/-- A consistent abstract genealogy must give a parent a level
    one higher than that of a child, when levels count generations back. -/
theorem generationGap (level : Person → Nat)
    (a : level «king-saul» = level «mefiboshet-son-of-saul» + 1)
    (b : level «king-saul» = level «jonathan1» + 1)
    (c : level «jonathan1» = level «mefiboshet» + 1) :
    level «mefiboshet-son-of-saul» = level «mefiboshet» + 1 := by
  omega

theorem distinctRoles {α : Type} (denotes : Person → α) (birth : α → Prop)
    (childless : ¬ birth (denotes «mikhal»))
    (born : birth (denotes «merab»)) :
    denotes «mikhal» ≠ denotes «merab» := by
  intro same
  exact childless (same.symm ▸ born)

theorem attributionIsBroader (birth raised : Person → Prop)
    (childless : ¬ birth «mikhal») (care : raised «mikhal»)
    (born : birth «merab») :
    (birth «mikhal» ∨ raised «mikhal») ∧ (birth «merab» ∨ raised «merab») ∧
    ¬ (∀ p, (birth p ∨ raised p) → birth p) := by
  exact ⟨Or.inr care,Or.inl born,fun h => childless (h _ (Or.inr care))⟩

def families (birth care other : Person) (sons fostered others : Nat) : Prop :=
  birth = «merab» ∧ care = «mikhal» ∧ other = «rizpah-the-daughter-of-aiyah» ∧
  sons = fostered ∧ others = 2 ∧ sons + others = 7

theorem fiveOnce (s f r : Nat)
    (h : families «merab» «mikhal» «rizpah-the-daughter-of-aiyah» s f r) :
    s = 5 ∧ f = 5 ∧ (s + f + r) - 7 = 5 := by
  unfold families at h
  omega

/-- Check how much overlap is needed without first identifying the groups. -/
def attributedCounts (birth care other : Person) (sons fostered others : Nat) :=
  birth = «merab» ∧ care = «mikhal» ∧ other = «rizpah-the-daughter-of-aiyah» ∧
  sons = 5 ∧ fostered = 5 ∧ others = 2

theorem overlapForced (s f r overlap : Nat)
    (h : attributedCounts «merab» «mikhal» «rizpah-the-daughter-of-aiyah» s f r)
    (cap : overlap ≤ min s f) :
    s + f + r - overlap ≤ 7 ↔ overlap = f ∧ s + f + r - overlap = 7 := by
  unfold attributedCounts at h
  omega

end Talmud.TwoMephibosheths
