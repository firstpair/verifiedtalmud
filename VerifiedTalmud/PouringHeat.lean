import VerifiedTalmud.Catalog

namespace Talmud.PouringHeat
open Catalog
set_option autoImplicit false

/-! Distinguish a prohibition, its proposed evidence and the
further question of definite cooking. -/
inductive Issue where | stream | sabbath | mixed

def interlocutor : Issue → Person
  | .stream => «rebbi-hananiah-b-rebbi-hillel»
  | _ => «rebbi-isaac-b-gufta»

def basis (q : Issue) (primary fire : Prop) :=
  match q with
  | .stream => primary
  | _ => fire

theorem definite_test (q : Issue) (p f : Prop)
    (h : interlocutor q = «rebbi-isaac-b-gufta») :
    basis q p f ↔ f := by
  cases q <;> simp [basis,interlocutor] at *
  exact False.elim ((by decide : «rebbi-hananiah-b-rebbi-hillel» ≠ «rebbi-isaac-b-gufta») h)

theorem distinguish (q : Issue) :
    basis q True False ↔ interlocutor q = «rebbi-hananiah-b-rebbi-hillel» := by
  cases q <;> simp [basis,interlocutor] <;> decide

theorem uniform (p f : Prop) :
    (∀ q r, basis q p f ↔ basis r p f) ↔ (p ↔ f) := by
  constructor
  · exact fun h => h .stream .mixed
  · intro h q r
    cases q <;> cases r <;> simp [basis,h]

/-- Can the shared vessel rule be explained by absorption alone? -/
def absorptionOnly (clay brass : Prop) := clay ∧ brass

theorem brass_objection (clay brass : Prop) (no : ¬ brass) :
    ¬ absorptionOnly clay brass := fun h => no h.2

def accounts (a : Person) (cooked clay brass : Prop) :=
  a = «rabbi-yonah» ∧ cooked ∨ absorptionOnly clay brass

theorem exhausted (clay brass cooked : Prop) (no : ¬ brass)
    (h : ∃ p, accounts p cooked clay brass) :
    accounts «rabbi-yonah» cooked clay brass := by
  obtain ⟨p,h⟩ := h
  rcases h with (⟨_,hc⟩ | h)
  · exact Or.inl ⟨rfl,hc⟩
  · exact False.elim (brass_objection clay brass no h)

end Talmud.PouringHeat
