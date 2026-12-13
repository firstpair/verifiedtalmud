import VerifiedTalmud.Catalog

namespace Talmud.CheeseDecree
open Catalog
set_option autoImplicit false

/-! The procedural response and a proposed substantive reason
for the decree are separate claims. -/
inductive Report where | newDecree | twelveMonths
def attributed (r : Report) (p : Person) :=
  p = «ulla» ∨ (r = .newDecree ∧ p = «rav-shmuel-b-abba»)

theorem transmission (r : Report) :
    (∃ p, attributed r p ∧ p ≠ «ulla») ↔
    attributed r «rav-shmuel-b-abba» := by
  have h : «rav-shmuel-b-abba» ≠ «ulla» := by decide
  constructor
  · rintro ⟨p,d,k⟩
    exact Or.inr ⟨(d.resolve_left k).1,rfl⟩
  · exact fun k => ⟨_,k,h⟩

theorem both_reports (p : Person) :
    (∀ r, attributed r p) ↔ p = «ulla» := by
  constructor
  · intro h
    simpa [attributed] using h .twelveMonths
  · exact fun h _ => Or.inl h

def waiting (months : Nat) := months < 12

theorem earliest (m : Nat) :
    ¬waiting (m + (12-m)) ∧ ∀ k, ¬waiting (m+k) → 12-m ≤ k := by
  unfold waiting
  constructor
  · omega
  · intro k
    omega

/-- Formalize the ancient premises invoked in the objection
without drawing practical food-safety conclusions. -/
def possible (dry aged : Prop) :=
  ∃ concern : Prop, concern ∧ (dry → ¬concern) ∧ (aged → ¬concern)

theorem objection (d a : Prop) : possible d a ↔ ¬(d ∨ a) := by
  constructor
  · rintro ⟨_,c,x,y⟩ (u | v)
    · exact x u c
    · exact y v c
  · intro h
    exact ⟨True,trivial,fun u _ => h (.inl u),fun v _ => h (.inr v)⟩

theorem independence (d a : Prop) (h : d ∨ a) :
    ∃ m n, waiting m ∧ ¬waiting n ∧ ¬possible d a :=
  ⟨0,12,by simp [waiting],by simp [waiting],fun k => (objection d a).mp k h⟩

end Talmud.CheeseDecree
