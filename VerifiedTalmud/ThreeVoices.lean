import VerifiedTalmud.Catalog

namespace Talmud.ThreeVoices
open Catalog
set_option autoImplicit false

/- The name in the middle quotation need not be its speaker.
   The last passage is attributed to the Holy Spirit, outside the
   catalog of human speakers. -/
inductive Voice where
  | human : Person → Voice
  | spirit
  deriving DecidableEq

def allocation (first middle mentioned : Person) (voice : Nat → Voice) :=
  first = «tamar» ∧ middle = «judah» ∧ mentioned = «shelah» ∧
    voice 0 = .human first ∧ voice 1 = .human middle ∧ voice 2 = .spirit

theorem no_merge (f : Nat → Voice)
    (h : allocation «tamar» «judah» «shelah» f) :
    f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 0 ≠ f 2 := by
  obtain ⟨_,_,_,a,b,c⟩ := h
  rw [a,b,c]
  decide

theorem mention (f : Nat → Voice)
    (h : allocation «tamar» «judah» «shelah» f) :
    ∀ i, i < 3 → f i ≠ .human «shelah» := by
  obtain ⟨_,_,_,a,b,c⟩ := h
  intro i hi
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl | rfl | rfl <;> simp [a,b,c] <;> decide

theorem two_labels_impossible (f : Nat → Voice)
    (h : allocation «tamar» «judah» «shelah» f) :
    ¬∃ code : Nat → Bool, ∃ decode : Bool → Voice, ∀ i, i < 3 → decode (code i) = f i := by
  rintro ⟨code,decode,hc⟩
  obtain ⟨a,b,c⟩ := no_merge f h
  have x := hc 0 (by decide)
  have y := hc 1 (by decide)
  have z := hc 2 (by decide)
  cases h₀ : code 0 <;> cases h₁ : code 1 <;> cases h₂ : code 2 <;> grind

end Talmud.ThreeVoices
