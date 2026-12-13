import VerifiedTalmud.Catalog

namespace Talmud.MinorDestiny
open Catalog
set_option autoImplicit false

def account (p : Person) (i a : Prop) := (p=«rabban-gamliel» ∧ ¬a) ∨ (p=«rabbi-akiva» ∧ (a ↔ i))

theorem consensus (i a : Prop) : (account «rabban-gamliel» i a ∧ account «rabbi-akiva» i a) ↔ ¬i ∧ ¬a := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold account at *
  grind

theorem inference (i a : Prop) (x : account «rabban-gamliel» i a ∨ account «rabbi-akiva» i a) (h : a) : i ∧ account «rabbi-akiva» i a ∧ ¬ account «rabban-gamliel» i a := by
  have distinct : «rabban-gamliel» ≠ «rabbi-akiva» := by decide
  unfold account at *
  grind

end Talmud.MinorDestiny
