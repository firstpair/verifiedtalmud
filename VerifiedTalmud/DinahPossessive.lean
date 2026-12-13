import VerifiedTalmud.Catalog
/-! Niddah 31a:24. SOURCE: two forms of affiliation in Genesis 46:15.
MODEL: restrict the observation to wording. No claim about physiology. -/
namespace Talmud.DinahPossessive
open Catalog

inductive Entry where | sons | daughter deriving DecidableEq
open Entry

def wording (e : Entry) (parent : Person) :=
  (e = sons ∧ parent = «leah») ∨ (e = daughter ∧ parent = «jacob»)

def named (e : Entry) (p : Person) := e = daughter ∧ p = «dinah»

theorem maternal (p : Person) : wording sons p ↔ p = «leah» := by simp [wording]

theorem paternal (p : Person) : wording daughter p ↔ p = «jacob» := by simp [wording]

theorem pronoun (e : Entry) (p : Person) (h : named e «dinah») :
    wording e p ↔ p = «jacob» := by rw [h.1,paternal]

theorem split (p : Person) : ¬(wording sons p ∧ wording daughter p) := by
  rw [maternal, paternal]
  rintro ⟨rfl, h⟩
  exact (by decide : «leah» ≠ «jacob») h

end Talmud.DinahPossessive
