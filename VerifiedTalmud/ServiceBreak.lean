import VerifiedTalmud.Catalog
/-! Taanit 4b:17–18, 5a:1–2. Index the five services starting at
Musaf on day eight: Musaf, Minḥa, evening, morning and Musaf.
Use a separate witness for Rav's retraction. No claim about prayer
beyond this window. -/
namespace Talmud.ServiceBreak
open Catalog

inductive Report where | early | later
open Report

def window (t : Nat) := t ≤ 4
def says (p : Person) (v : Report) (t : Nat) :=
  window t ∧ match v with
  | early => (p = «rav» ∧ (t = 0 ∨ t = 4)) ∨ (p = «shmuel-(amora)» ∧ (t ≤ 1 ∨ t = 4))
  | later => p = «rav» ∨ p = «rava» ∨ p = «rav-sheshet»

def persists (p : Person) (v : Report) :=
  ∀ i j, i ≤ j → window j → says p v i → says p v j

theorem mincha (t : Nat) :
    (says «shmuel-(amora)» early t ∧ ¬ says «rav» early t) ↔ t = 1 := by
  simp [says,window,show «shmuel-(amora)» ≠ «rav» by decide,
    show «rav» ≠ «shmuel-(amora)» by decide]; omega

theorem first_subset (t : Nat) (h : says «rav» early t) :
    says «shmuel-(amora)» early t := by
  simp [says,show «rav» ≠ «shmuel-(amora)» by decide,
    show «shmuel-(amora)» ≠ «rav» by decide] at *
  exact ⟨h.1,by omega⟩

theorem joint_break (t : Nat) (w : window t) :
    (¬ says «rav» early t ∧ ¬ says «shmuel-(amora)» early t) ↔ t = 2 ∨ t = 3 := by
  simp [says,w,show «shmuel-(amora)» ≠ «rav» by decide,
    show «rav» ≠ «shmuel-(amora)» by decide]
  unfold window at w; omega

theorem breaks :
    ¬ persists «rav» early ∧ ¬ persists «shmuel-(amora)» early := by
  constructor
  · intro h
    have e := h 0 1 (by decide) (by unfold window; decide) ⟨by unfold window; decide,.inl ⟨rfl,.inl rfl⟩⟩
    exact (mincha 1).mpr rfl |>.2 e
  · intro h
    have e := h 1 2 (by decide) (by unfold window; decide) ((mincha 1).mpr rfl).1
    exact ((joint_break 2 (by unfold window; decide)).mpr (.inl rfl)).2 e

theorem reported (p : Person) :
    (says p later 0 ∧ persists p later) ↔
    p = «rava» ∨ p = «rav-sheshet» ∨ p = «rav» := by
  simp only [persists,says,window]
  constructor
  · rintro ⟨⟨_,h⟩,_⟩; grind
  · intro h
    exact ⟨⟨by decide,by grind⟩,fun _ _ _ w e => ⟨w,e.2⟩⟩

theorem correction (i : Nat) :
    (says «rav» later i ∧ ¬ says «rav» early i) ↔ 1 ≤ i ∧ i ≤ 3 := by
  simp [says,window,show «rav» ≠ «shmuel-(amora)» by decide]; omega

theorem reconcile (p : Person) (h : p = «rava» ∨ p = «rav-sheshet») (i : Nat) :
    says «rav» later i ↔ says p later i := by
  rcases h with rfl|rfl <;> simp [says]

theorem shared_musaf (t : Nat) :
    (says «rav» early t ∧ says «shmuel-(amora)» early t ∧ says «rav» later t) ↔
    t = 0 ∨ t = 4 := by
  simp [says,window,show «rav» ≠ «shmuel-(amora)» by decide,
    show «shmuel-(amora)» ≠ «rav» by decide]; omega

-- A field of observations separates the three patterns when each
-- successive expansion of the practice is visible somewhere in it.
theorem observations (observed : Nat → Prop) :
    ((∃ i, observed i ∧ says «shmuel-(amora)» early i ∧ ¬ says «rav» early i) ∧
     (∃ j, observed j ∧ says «rav» later j ∧ ¬ says «shmuel-(amora)» early j)) ↔
    observed 1 ∧ (observed 2 ∨ observed 3) := by
  have t (j : Nat) :
      (says «rav» later j ∧ ¬ says «shmuel-(amora)» early j) ↔ j = 2 ∨ j = 3 := by
    simp [says,window,show «shmuel-(amora)» ≠ «rav» by decide]; omega
  simp only [mincha,t]
  constructor
  · rintro ⟨⟨_,x,rfl⟩,j,y,h⟩
    rcases h with rfl|rfl
    · exact ⟨x,.inl y⟩
    · exact ⟨x,.inr y⟩
  · rintro ⟨x,y|y⟩
    · exact ⟨⟨1,x,rfl⟩,2,y,.inl rfl⟩
    · exact ⟨⟨1,x,rfl⟩,3,y,.inr rfl⟩
end Talmud.ServiceBreak
