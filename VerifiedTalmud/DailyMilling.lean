import VerifiedTalmud.Catalog

namespace Talmud.DailyMilling
open Catalog

/- SOURCE: Jerusalem Talmud Demai 3:4:2.
MODELING: Yohanan’s rule after a miller’s exchange asks for evidence on the day in question. Model reports as sets of days expressed by predicates. Contrast the proposed inference from a single day to every day without applying that inference to the mill. -/

def concern (p : Person) (e : Nat → Prop) (d : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ e d

theorem extrapolation (e : Nat → Prop) :
    (∀ d, (∃ i, e i) → concern «rabbi-yochanan-b-napacha» e d) ↔
     (∀ i, ¬e i) ∨ (∀ i, e i) := by
  constructor
  · intro h
    by_cases a : ∃ i, e i
    · exact Or.inr fun d => (h d a).2
    · exact Or.inl fun i b => a ⟨i,b⟩
  · rintro (h|h) d ⟨i,h'⟩
    · exact False.elim (h i h')
    · exact ⟨rfl,h d⟩

theorem addedDay (e : Nat → Prop) (i d : Nat) :
    (concern «rabbi-yochanan-b-napacha» (fun k => e k ∨ k=i) d ∧
    ¬concern «rabbi-yochanan-b-napacha» e d) ↔ d=i ∧ ¬e d := by
  unfold concern
  grind

end Talmud.DailyMilling
