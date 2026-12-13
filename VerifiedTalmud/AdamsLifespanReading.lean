import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:2:6. Adam’s life of almost a millennium challenges the reading of 120 as a lifespan. The alternative applies the number to a subsequent interval.
MODEL: Compare the two possible starting points for an interval of 120 years. Keep the physical claim and the passage’s further objections open.
-/
namespace Talmud.AdamsLifespanReading
open Catalog

def test (v : Person) (death stop : Nat) (later : Prop) := v=«adam» ∧ ((later ∧ stop=death+120) ∨ (¬later ∧ stop=120))

theorem criterion (d s : Nat) (h : 120<d) :
    (∃ b, test «adam» d s b ∧ d≤s) ↔ s=d+120 := by
  constructor
  · rintro ⟨b,k,q⟩
    simp [test] at k <;> grind
  · intro k
    exact ⟨True,by simp [test,k]⟩

theorem boundary (d s t : Nat) (h : test «adam» d s False) (k : test «adam» d t True) :
    t-s=d ∧ (s=t ↔ d=0) := by
  simp [test] at * <;> grind

end Talmud.AdamsLifespanReading
