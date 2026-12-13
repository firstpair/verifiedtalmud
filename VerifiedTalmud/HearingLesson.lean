import VerifiedTalmud.Catalog
/-! Jerusalem Kiddushin 1:7:4. The two preparatory events have
independent times. Model noninterruption as permission to continue.
For the quotation rule represent the two available endpoints by name.
The first/last distinction does not depend on the order of narration. -/
namespace Talmud.HearingLesson
open Catalog
def started (authority : Person) (belt shoe now : Nat) :=
  (authority = «rabbi-zerika» ∧ belt ≤ now) ∨ (authority = «rav» ∧ shoe ≤ now)

theorem markers (b s t : Nat) :
    (started «rabbi-zerika» b s t ↔ b ≤ t) ∧
    (started «rav» b s t ↔ s ≤ t) := by
  simp [started,show «rabbi-zerika» ≠ «rav» by decide,show «rav» ≠ «rabbi-zerika» by decide]

theorem common (b s t : Nat) :
    (started «rabbi-zerika» b s t ∧ started «rav» b s t) ↔ max b s ≤ t := by
  rw [(markers b s t).1,(markers b s t).2]; omega

theorem interval (b s t : Nat) :
    (¬ (started «rabbi-zerika» b s t ↔ started «rav» b s t)) ↔
    min b s ≤ t ∧ t < max b s := by
  rw [(markers b s t).1,(markers b s t).2]; omega

theorem recover (b s : Nat) :
    (∀ t, started «rabbi-zerika» b s t ↔ started «rav» b s t) ↔ b = s := by
  simp only [(markers _ _ _).1,(markers _ _ _).2]
  constructor
  · intro h; have := h b; have := h s; omega
  · rintro rfl t; rfl

def objection (student teacher : Person) (b s t : Nat) :=
  student = «rabbi-chiyya-b-abba» ∧ teacher = «rabbi-yehoshua-b-levi» ∧
  (started «rabbi-zerika» b s t ∨ started «rav» b s t)

theorem enough (b s t : Nat) :
    objection «rabbi-chiyya-b-abba» «rabbi-yehoshua-b-levi» b s t ↔ min b s ≤ t := by
  simp [objection,(markers b s t).1,(markers b s t).2]; omega

theorem undressed (b s t : Nat) (h : b ≤ t) (k : s ≤ t) :
    objection «rabbi-chiyya-b-abba» «rabbi-yehoshua-b-levi» b s t ∧
    (started «rabbi-zerika» b s t ↔ started «rav» b s t) := by
  rw [enough,(markers b s t).1,(markers b s t).2]; omega

inductive Citation where | chain (origin : Person) | one (name : Person)
open Citation
def allowed (p : Person) (full : Prop) (first last : Person) (c : Citation) :=
  p = «rabbi-yochanan-b-napacha» ∧
    ((full ∧ c = chain «moses») ∨ (¬ full ∧ (c = one first ∨ c = one last)))

theorem invariant (f : Prop) (a b : Person) (c : Citation) :
    allowed «rabbi-yochanan-b-napacha» f a b c ↔
    allowed «rabbi-yochanan-b-napacha» f b a c := by simp [allowed, or_comm]

theorem recover_chain (f : Prop) (a b x : Person) :
    allowed «rabbi-yochanan-b-napacha» f a b (chain x) ↔ f ∧ x = «moses» := by
  simp [allowed]

theorem unique_fallback (a b : Person) :
    (∀ x y, allowed «rabbi-yochanan-b-napacha» False a b x →
      allowed «rabbi-yochanan-b-napacha» False a b y → x = y) ↔ a = b := by
  simp only [allowed, false_and, not_false_eq_true, true_and, false_or]
  constructor
  · intro h; exact Citation.one.inj (h _ _ (.inl rfl) (.inr rfl))
  · rintro rfl x y h k
    rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> rfl
end Talmud.HearingLesson
