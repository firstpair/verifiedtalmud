import VerifiedTalmud.Catalog

/-! Beitzah 25b:10–15. Keep the question of using a chair for a
public need distinct from the question of how it is borne. Only the
expressly reported exceptions are represented. -/
namespace Talmud.Shoulders
open Catalog

inductive Why where
  | fear | crowd
  deriving DecidableEq
open Why

def special (p : Person) (why : Why) (version : Why) :=
  (p = «yalta» ∧ why = fear) ∨
  ((p = «amemar» ∨ p = «mar-zutra») ∧ why = version)

theorem fixed (p : Person) (r : Why) :
    (∀ v, special p r v) ↔ p = «yalta» ∧ r = fear := by
  constructor
  · intro h
    have a := h fear
    have b := h crowd
    unfold special at *
    grind
  · exact fun h _ => .inl h

theorem variation (p : Person) :
    (∃ r, special p r fear ∧ ¬ special p r crowd) ↔
    p = «amemar» ∨ p = «mar-zutra» := by
  constructor
  · rintro ⟨r,h,n⟩
    exact (h.resolve_left fun e => n (.inl e)).1
  · intro h
    refine ⟨fear,.inr ⟨h,rfl⟩,?_⟩
    rintro (⟨e,_⟩|⟨_,e⟩)
    · subst p
      exact (by decide : ¬ («yalta» = «amemar» ∨ «yalta» = «mar-zutra»)) h
    · cases e

theorem linked (v : Why) (r s : Why) :
    (special «amemar» r v ∧ special «mar-zutra» s v) ↔ r = v ∧ s = v := by
  cases r <;> cases s <;> cases v <;> simp [special,
    show «amemar» ≠ «yalta» by decide, show «mar-zutra» ≠ «yalta» by decide]

theorem cannot_split :
    ¬ ∃ v, special «amemar» fear v ∧ special «mar-zutra» crowd v := by
  rintro ⟨v,h⟩
  obtain ⟨e,f⟩ := (linked v _ _).mp h
  cases e.trans f.symm

theorem exceptional (p : Person) :
    (∀ v, ∃ r, special p r v) ↔ p = «yalta» ∨ p = «amemar» ∨ p = «mar-zutra» := by
  constructor
  · intro h
    obtain ⟨r,h⟩ := h fear
    exact h.imp And.left And.left
  · rintro (h|h) v
    · exact ⟨fear,.inl ⟨h,rfl⟩⟩
    · exact ⟨v,.inr ⟨h,rfl⟩⟩

-- MODELING: a baseline permission plus the exceptional route.
def ordinary (authority : Person) (need shoulder : Prop) :=
  authority = «rabbi-ammi» ∧ need ∧ ¬ shoulder

def covered (p : Person) (v : Why) (need shoulder : Prop) :=
  ordinary «rabbi-ammi» need shoulder ∨ (shoulder ∧ ∃ r, special p r v)

theorem shoulder_case (v : Why) (need : Prop) :
    covered «yalta» v need True ∧ ¬ ordinary «rabbi-ammi» need True :=
  ⟨.inr ⟨trivial,fear,.inl ⟨rfl,rfl⟩⟩,fun h => h.2.2 trivial⟩

theorem ordinary_only (p : Person) (need : Prop) (v : Why) :
    covered p v need False ↔ need := by
  simp [covered,ordinary]

theorem scope (p : Person) (need shoulder : Prop) (v : Why) :
    (covered p v need shoulder ∧ ¬ ordinary «rabbi-ammi» need shoulder) ↔
    shoulder ∧ (p = «yalta» ∨ p = «amemar» ∨ p = «mar-zutra») := by
  constructor
  · rintro ⟨h,n⟩
    obtain ⟨s,_,w⟩ := h.resolve_left n
    exact ⟨s,w.imp And.left And.left⟩
  · rintro ⟨s,h⟩
    exact ⟨.inr ⟨s,(exceptional _).mpr h v⟩,fun z => z.2.2 s⟩

end Talmud.Shoulders
