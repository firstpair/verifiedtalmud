import VerifiedTalmud.Catalog

namespace Talmud.QualifiedWife
open Catalog
set_option autoImplicit false

def status (p : Person) (q d : Prop) := p=«rabbi-chiyya» ∧ ((q → d) ∧ (¬q → ¬d))

theorem recover (q d : Prop) (h : status «rabbi-chiyya» q d) : (d → q) ∧ (¬d → ¬q) := by
  unfold status at *
  grind

theorem separate (q d : Prop) (h : status «rabbi-chiyya» q d) : status «rabbi-chiyya» (¬q) (¬d) ∧ ¬status «rabbi-chiyya» (¬q) d := by
  unfold status at *
  by_cases a : q <;> simp [a] at * <;> grind

end Talmud.QualifiedWife
