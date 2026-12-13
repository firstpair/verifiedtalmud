import VerifiedTalmud.Catalog
/-! Shevuot 34b:3–6. SOURCE: more than one version of both the
denial and the answer. MODEL: natural numbers index occasions, not
the number of witnesses. Record contradiction separately from the
inference about credibility. A memory excuse is an objection, not a
claim that the person did forget. -/
namespace Talmud.PillarDenial
open Catalog

def clashes (judge : Person) (ever : Bool) (entry : Nat → Prop) (caseTime : Nat) :=
  (judge = «rabbi-shimon-b-lakish» ∧ ∃ t, entry t) ∨
  (judge = «rav-nachman-b-yaakov» ∧ ∃ t, entry t ∧ (ever = true ∨ t = caseTime))

theorem narrow (e : Nat → Prop) (k : Nat) : clashes «rav-nachman-b-yaakov» false e k ↔ e k := by
  simp [clashes,«rav-nachman-b-yaakov»,«rabbi-shimon-b-lakish»]

theorem never (e : Nat → Prop) (k : Nat) :
    (clashes «rav-nachman-b-yaakov» true e k ↔ clashes «rabbi-shimon-b-lakish» false e k) ∧
    (clashes «rav-nachman-b-yaakov» true e k ↔ ∃ t, e t) := by
  simp [clashes,«rav-nachman-b-yaakov»,«rabbi-shimon-b-lakish»]

theorem gap (e : Nat → Prop) (k : Nat) :
    (clashes «rabbi-shimon-b-lakish» false e k ∧ ¬ clashes «rav-nachman-b-yaakov» false e k) ↔
      (∃ t, t ≠ k ∧ e t) ∧ ¬ e k := by
  rw [narrow,← (never e k).1,(never e k).2]
  constructor
  · rintro ⟨⟨t,a⟩,h⟩
    exact ⟨⟨t,fun eq => h (eq ▸ a),a⟩,h⟩
  · rintro ⟨⟨t,_,a⟩,h⟩; exact ⟨⟨t,a⟩,h⟩

theorem strict (k : Nat) :
    ∃ e, clashes «rav-nachman-b-yaakov» true e k ∧ ¬ clashes «rav-nachman-b-yaakov» false e k := by
  refine ⟨fun t => t = k+1,?_⟩
  rw [narrow,(never _ _).2]; simp

theorem merge (e f : Nat → Prop) (k : Nat) (b : Bool) :
    clashes «rav-nachman-b-yaakov» b (fun t => e t ∨ f t) k ↔ clashes «rav-nachman-b-yaakov» b e k ∨ clashes «rav-nachman-b-yaakov» b f k := by
  cases b
  · simp only [narrow]
  · simp only [(never _ _).2,exists_or]

def unexcused (critic : Person) (entry salient : Nat → Prop) :=
  critic = «rava» ∧ ∃ t, entry t ∧ salient t

theorem weakened (e s : Nat → Prop) (k : Nat) :
    unexcused «rava» e s → clashes «rav-nachman-b-yaakov» true e k := by
  rintro ⟨_,t,a,_⟩
  exact (never e k).2.mpr ⟨t,a⟩

theorem objection (e s : Nat → Prop) (k : Nat) :
    (clashes «rav-nachman-b-yaakov» true e k ∧ ¬ unexcused «rava» e s) ↔
    (∃ t, e t) ∧ ∀ t, e t → ¬ s t := by
  rw [(never _ _).2]; simp [unexcused]

theorem criterion (s : Nat → Prop) (k : Nat) :
    (∀ e, clashes «rav-nachman-b-yaakov» true e k → unexcused «rava» e s) ↔ ∀ t, s t := by
  constructor
  · intro h t
    obtain ⟨_,u,a,b⟩ := h (fun i => i = t) ((never _ _).2.mpr ⟨t,rfl⟩)
    exact a ▸ b
  · intro h e c
    obtain ⟨t,a⟩ := (never _ _).2.mp c
    exact ⟨rfl,t,a,h t⟩

end Talmud.PillarDenial
