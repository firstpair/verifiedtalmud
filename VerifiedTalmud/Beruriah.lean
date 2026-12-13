import VerifiedTalmud.Catalog

/-! Berakhot 10a:2–4. MODELING: keep the group of neighbors fixed.
Compare stopping the misconduct with removing everyone who committed it.
The conclusion of the account records repentance. This is not a theory
of the effects of prayer or of the rest of the psalm. -/
namespace Talmud.Beruriah
open Catalog

inductive Fate where | persists | changes | gone
  deriving DecidableEq
open Fate

def aim (speaker : Person) (neighbors : Person → Prop) (outcome : Person → Fate) :=
  ∀ p, neighbors p →
    (speaker = «rabbi-meir» ∧ outcome p = gone) ∨
    (speaker = «beruriah» ∧ outcome p = changes)

def ceased (group : Person → Prop) (f : Person → Fate) :=
  ∀ p, group p → f p ≠ persists

theorem original (g : Person → Prop) (f : Person → Fate) :
    aim «rabbi-meir» g f ↔ ∀ p, g p → f p = gone := by
  simp [aim,show «rabbi-meir» ≠ «beruriah» by decide]

theorem revised (g : Person → Prop) (f : Person → Fate) :
    aim «beruriah» g f ↔ ceased g f ∧ ∀ p, g p → f p ≠ gone := by
  simp only [aim,ceased]
  have ne : «beruriah» ≠ «rabbi-meir» := by decide
  constructor
  · intro h
    constructor <;> intro p hp <;> have e := h p hp <;> grind
  · rintro ⟨h,k⟩ p hp
    specialize h p hp
    specialize k p hp
    right
    cases e : f p <;> simp_all

theorem both_end_misconduct (g : Person → Prop) (f : Person → Fate)
    (h : aim «rabbi-meir» g f ∨ aim «beruriah» g f) : ceased g f := by
  rcases h with h|h
  · intro p hp
    rw [(original _ _).mp h p hp]
    decide
  · exact ((revised _ _).mp h).1

theorem incompatible (g : Person → Prop) (f : Person → Fate) :
    (aim «rabbi-meir» g f ∧ aim «beruriah» g f) ↔ ¬ ∃ p, g p := by
  rw [original,revised]
  unfold ceased
  grind

theorem end_alone (g : Person → Prop) (h : ∃ p, g p) :
    ∃ f, ceased g f ∧ ¬ aim «beruriah» g f := by
  refine ⟨fun _ => gone,fun _ _ => by simp,?_⟩
  exact fun k => (incompatible _ _).mp ⟨(original _ _).mpr (fun _ _ => rfl),k⟩ h

theorem mixed (g : Person → Prop) (f : Person → Fate) (h : ceased g f) :
    (¬ aim «beruriah» g f ∧ ¬ aim «rabbi-meir» g f) ↔
    (∃ p, g p ∧ f p = gone) ∧ (∃ q, g q ∧ f q = changes) := by
  rw [revised,original]
  unfold ceased at h
  constructor
  · rintro ⟨a,b⟩
    have n : ¬ ∀ p, g p → f p ≠ gone := fun k => a ⟨h,k⟩
    obtain ⟨p,hp⟩ := Classical.not_forall.mp n
    obtain ⟨q,hq⟩ := Classical.not_forall.mp b
    have d := h q
    refine ⟨⟨p,by grind⟩,q,?_⟩
    cases e : f q <;> grind
  · grind

theorem surviving (g : Person → Prop) (f : Person → Fate) (h : ∃ p, g p)
    (k : aim «beruriah» g f) :
    ∃ p, g p ∧ f p = changes ∧ ¬ aim «rabbi-meir» g f := by
  obtain ⟨p,hp⟩ := h
  have x := k p hp
  have ne : «beruriah» ≠ «rabbi-meir» := by decide
  exact ⟨p,hp,(x.resolve_left fun a => ne a.1).2,
    fun y => (incompatible _ _).mp ⟨y,k⟩ ⟨p,hp⟩⟩

end Talmud.Beruriah
