import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 42a:7. Opposing preferences undermine a necessary-benefit argument.
MODEL: one binary allocation choice. Receiving the preferred terrain
counts as benefit for this test alone.
-/
namespace Talmud.MountainLots
open Catalog

variable {α : Type}
def benefits (reporter : Person) (pref : α → Bool) (choice : Bool) :=
  reporter = «rav-giddel» ∧ ∀ i, pref i = choice

theorem uniform [Nonempty α] (p : α → Bool) :
    (∃ c, benefits «rav-giddel» p c) ↔ ∀ i j, p i = p j := by
  constructor
  · rintro ⟨c,h⟩ i j
    exact (h.2 i).trans (h.2 j).symm
  · intro h
    obtain ⟨i⟩ := ‹Nonempty α›
    exact ⟨p i,rfl,fun j => h j i⟩

theorem opposed (p : α → Bool) (a b : α) (h : p a ≠ p b) :
    (∀ x, ∃ c, p x = c) ∧ ¬∃ c, benefits «rav-giddel» p c := by
  haveI : Nonempty α := ⟨a⟩
  exact ⟨fun x => ⟨_,rfl⟩,fun e => h ((uniform p).mp e a b)⟩

theorem information (p : α → Bool) (signal : α → Bool) :
    (∃ assign : Bool → Bool, ∀ a, p a = assign (signal a)) ↔
      ∀ a b, signal a = signal b → p a = p b := by
  constructor
  · rintro ⟨f,h⟩ a b eq
    rw [h a,h b,eq]
  · intro h
    classical
    refine ⟨fun s => decide (∃ i, signal i = s ∧ p i = true),fun a => ?_⟩
    cases e : p a with
    | false =>
      have no : ¬∃ i, signal i = signal a ∧ p i = true := by
        rintro ⟨i,s,r⟩
        have := h i a s
        grind
      simp [no]
    | true =>
      have yes : ∃ i, signal i = signal a ∧ p i = true := ⟨a,rfl,e⟩
      simp [yes]

theorem individualLot :
    ¬∃ c, benefits «rav-giddel» (fun possiblePreference : Bool => possiblePreference) c := by
  exact (opposed id true false (by decide)).2

end Talmud.MountainLots
