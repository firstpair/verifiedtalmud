import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 7:2:1. Meir's scope for דגן exceeds that of תבואה. Dry Egyptian beans distinguish the two, while the Sages restrict דגן to the five kinds.
MODEL: retain the Hebrew terms. Test just the five kinds, dry Egyptian beans and the named exclusions.
-/
namespace Talmud.GrainTerms
open Catalog

inductive Food where
  | five | bean | fruit | vegetable
  deriving DecidableEq

def banned (v : Person) (dagan : Prop) (x : Food) :=
  v = «rabbi-meir» ∧ (x = .five ∨ dagan ∧ x = .bean)

theorem separator (x : Food) :
    (banned «rabbi-meir» True x ∧ ¬banned «rabbi-meir» False x) ↔ x = .bean := by
  cases x <;> simp [banned]

theorem representative {α : Type} (foods : α → Food) :
    (∀ i, banned «rabbi-meir» True (foods i) ↔ foods i = .five) ↔
      ¬ ∃ i, foods i = .bean := by
  constructor
  · rintro h ⟨i,e⟩
    have a := h i
    simp [banned,e] at a
  · intro h i
    have a : foods i ≠ .bean := fun k => h ⟨i,k⟩
    simp [banned,a]

theorem inferTerm (d : Prop) :
    (∀ f, banned «rabbi-meir» d f ↔ f = .five) ↔ ¬d := by
  constructor
  · intro h
    have k := h .bean
    simp [banned] at k
    exact k
  · intro h f
    simp [banned,h]

end Talmud.GrainTerms
