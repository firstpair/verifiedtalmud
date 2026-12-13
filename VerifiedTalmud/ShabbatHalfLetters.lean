import VerifiedTalmud.Catalog

namespace Talmud.ShabbatHalfLetters
open Catalog
set_option autoImplicit false

def assessment (p : Person) (s l : Prop) := (p=«rabban-gamliel» ∧ (l ↔ ¬s)) ∨ (p=«rabbi-akiva» ∧ ¬l)

theorem concession (s l m : Prop) (h : assessment «rabban-gamliel» s l) (k : assessment «rabbi-akiva» s m) : (l ↔ m) ↔ s := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold assessment at *
  grind

theorem other (l s : Prop) (h : assessment «rabban-gamliel» s l) (e : l) : ¬assessment «rabbi-akiva» s l ∧ ¬s := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold assessment at *
  grind

end Talmud.ShabbatHalfLetters
