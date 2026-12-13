import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:1:7. Maisha's challenge concerns the strength of the
example. Following note 44, consider cases without contrary indications
and allow rooting of a single onion to be wanted even when a heap is not.
MODEL: Sabbath exemption is a one-way implication. Zeira's test for
aftergrowth concerns a separate Sabbatical-year prohibition.
-/

namespace Talmud.OnionRoots
open Catalog

inductive Lot where | heap | single

def presumption (speaker : Person) (wants : Lot → Prop) :=
  speaker = «rabbi-meyasha» ∧ ¬wants .heap

def exempt (teacher : Person) (wants free : Lot → Prop) :=
  teacher = «rabbi-yannai» ∧ (¬wants .heap → free .heap)

def prohibited (speaker : Person) (wants ban : Lot → Prop) :=
  speaker = «rav-zera» ∧ ∀ l, ban l ↔ wants l

theorem heapConsequence (w f b : Lot → Prop)
    (m : presumption «rabbi-meyasha» w) (y : exempt «rabbi-yannai» w f)
    (z : prohibited «rav-zera» w b) : f .heap ∧ ¬b .heap := by
  exact ⟨y.2 m.2, fun hb => m.2 ((z.2 .heap).mp hb)⟩

theorem singleUndetermined (answer : Prop) :
    ∃ w b f, presumption «rabbi-meyasha» w ∧ exempt «rabbi-yannai» w f ∧
      prohibited «rav-zera» w b ∧ (b .single ↔ answer) := by
  let desire : Lot → Prop := fun l => l = .single ∧ answer
  exact ⟨desire, desire, fun _ => True, ⟨rfl, fun h => by cases h.1⟩,
    ⟨rfl, fun _ => trivial⟩, ⟨rfl, fun _ => Iff.rfl⟩, ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩⟩

theorem missingCase (w b : Lot → Prop)
    (m : presumption «rabbi-meyasha» w)
    (z : prohibited «rav-zera» w b) :
    (∀ l, ¬b l) ↔ ¬w .single := by
  constructor
  · exact fun all hw => all .single ((z.2 .single).mpr hw)
  · intro hs l h
    have hw := (z.2 l).mp h
    cases l with
    | heap => exact m.2 hw
    | single => exact hs hw

theorem cannotReverse (f : Lot → Prop) (hf : f .heap) :
    ∃ w b, exempt «rabbi-yannai» w f ∧ prohibited «rav-zera» w b ∧ b .heap := by
  exact ⟨fun _ => True, fun _ => True, ⟨rfl, fun _ => hf⟩,
    ⟨rfl, fun _ => Iff.rfl⟩, trivial⟩

end Talmud.OnionRoots
