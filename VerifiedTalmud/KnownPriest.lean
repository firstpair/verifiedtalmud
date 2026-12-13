import VerifiedTalmud.Catalog

namespace Talmud.KnownPriest
open Catalog

/- SOURCE: Jerusalem Megillah 4:8:1–2.
MODELING: Reconstruct the distinction between a familiar local
audience and visitors by a universal familiarity test. This is
a sufficient model for the exchange, not a numerical crowd rule. -/

def familiar (asker : Person) {α : Type} (audience knows : α → Prop) :=
  asker = «rebbi-naftali» ∧ ∀ x, audience x → knows x

theorem combined {α : Type} (locals guests knows : α → Prop) :
    familiar «rebbi-naftali» (fun x => locals x ∨ guests x) knows ↔
      familiar «rebbi-naftali» locals knows ∧ familiar «rebbi-naftali» guests knows := by
  simp [familiar]
  grind

theorem exceptionLost {α : Type} (locals guests knows : α → Prop)
    (h : familiar «rebbi-naftali» locals knows) :
    ¬ familiar «rebbi-naftali» (fun x => locals x ∨ guests x) knows ↔
      ∃ x, guests x ∧ ¬ knows x := by
  rw [combined]
  simp [familiar] at *
  grind

def concern (speaker : Person) (looks diverted : Prop) :=
  speaker = «rabbi-haggai» ∧ looks ∧ diverted

theorem attentive (looks diverted : Prop) :
    (looks ∧ ¬ concern «rabbi-haggai» looks diverted) ↔ looks ∧ ¬ diverted := by
  unfold concern
  grind

theorem sharedRule {α : Type} (looks distracted : α → Prop) :
    (∀ x, looks x ↔ concern «rabbi-haggai» (looks x) (distracted x)) ↔
      ∀ x, looks x → distracted x := by
  simp [concern]

end Talmud.KnownPriest
