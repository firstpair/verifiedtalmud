import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:8:5. The two size arguments run in opposite directions.
MODEL: a predicate on square side lengths. "Movable" and "land"
are treated as incompatible classifications only in the consistency test.
The word analogy on square features is not an order argument.
-/

namespace Talmud.AltarDimensions
open Catalog

def sizeInference (speaker : Person) (p : Nat → Prop) :=
  (speaker = «rebbi-shiloh-from-kefar-tamarta» ∧ p 1 ∧
    ∀ a b, a ≤ b → p a → p b) ∨
  (speaker = «rabbi-ila-jerusalem» ∧ p 5 ∧
    ∀ a b, a ≤ b → p b → p a)

theorem commonInterval (land movable : Nat → Prop)
    (s : sizeInference «rebbi-shiloh-from-kefar-tamarta» land)
    (h : sizeInference «rabbi-ila-jerusalem» movable)
    (side : Nat) (lo : 1 ≤ side) (hi : side ≤ 5) :
    land side ∧ movable side := by
  simp [sizeInference, «rebbi-shiloh-from-kefar-tamarta», «rabbi-ila-jerusalem»] at s h
  exact ⟨s.2 1 side lo s.1, h.2 side 5 hi h.1⟩

theorem distinctReadings (p : Nat → Prop)
    (s : sizeInference «rebbi-shiloh-from-kefar-tamarta» p) :
    ¬sizeInference «rabbi-ila-jerusalem» (fun n => ¬p n) := by
  intro h
  have pair := commonInterval _ _ s h 5 (by decide) (by decide)
  exact pair.2 pair.1

theorem sharpBounds (side : Nat) :
    (∀ land movable, sizeInference «rebbi-shiloh-from-kefar-tamarta» land →
      sizeInference «rabbi-ila-jerusalem» movable → land side ∧ movable side) ↔
      1 ≤ side ∧ side ≤ 5 := by
  constructor
  · intro test
    exact test (fun n => 1 ≤ n) (fun n => n ≤ 5)
      (Or.inl ⟨rfl, Nat.le_refl _, fun _ _ h a => Nat.le_trans a h⟩)
      (Or.inr ⟨rfl, Nat.le_refl _, fun _ _ h b => Nat.le_trans h b⟩)
  · exact fun h _ _ s t => commonInterval _ _ s t side h.1 h.2

theorem sizeAloneInsufficient :
    ∃ p : Nat → Prop, p 1 ∧ ¬p 5 ∧ ¬sizeInference «rebbi-shiloh-from-kefar-tamarta» p := by
  refine ⟨fun x => x = 1, rfl, by decide, ?_⟩
  intro h
  simp [sizeInference, «rebbi-shiloh-from-kefar-tamarta», «rabbi-ila-jerusalem»] at h
  have h' := h 1 5 (by decide) rfl
  omega

end Talmud.AltarDimensions
