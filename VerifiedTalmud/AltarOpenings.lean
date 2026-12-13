import VerifiedTalmud.Catalog
/-! 22a:5–6. DISPUTE Two reports about Rabbi Natan’s comparison. The unnumbered Kahana is left as the first version. -/
namespace Talmud.AltarOpenings
open Catalog

inductive Clause where | building | offering deriving DecidableEq
abbrev opens (version : Option Person) (p : Person) (c : Clause) :=
  if version = some «rebbi-tavyome» then c = .building ∧ p = «abaye»
  else c = .building ∨ p = «abaye»

theorem switch (v : Option Person) (c : Clause) :
    (opens v «abaye» c ∧ ¬opens v «rava» c) ↔ (c = .building ↔ v = some «rebbi-tavyome») := by
  have ne : «rava» ≠ «abaye» := by decide
  by_cases h : v = some «rebbi-tavyome» <;> cases c <;> simp [opens,h,ne]

theorem coincidence (c : Clause) : opens none «rava» c ↔ opens (some «rebbi-tavyome») «abaye» c := by
  cases c <;> decide

theorem finalRule (v : Option Person) (p : Person) (hp : p = «abaye» ∨ p = «rava») :
    (∀ c, ¬ opens v p c) ↔ v = some «rebbi-tavyome» ∧ p = «rava» := by
  have ne : «rava» ≠ «abaye» := by decide
  rcases hp with rfl|rfl <;> by_cases h : v = some «rebbi-tavyome» <;> simp [opens,h,ne,Ne.symm ne]
  exact ⟨.building,trivial⟩

end Talmud.AltarOpenings
