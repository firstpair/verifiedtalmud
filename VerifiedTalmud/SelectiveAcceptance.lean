import VerifiedTalmud.Catalog

namespace Talmud.SelectiveAcceptance
open Catalog

/- SOURCE: Keritot 16b:10.
MODELING: Use only the account in this paragraph. Distinguish the proposal covering two kinds of separation from its partial acceptance by Akiva. -/

def offered (p : Person) (days : Prop) (derivatives : Prop) := p=Person.eliezer ∧ days ∧ derivatives

def accepted (p : Person) (days : Prop) (derivatives : Prop) := p=Person.akiva ∧ days ∧ ¬derivatives

theorem differentScopes (days : Prop) (derivatives : Prop) : (offered Person.eliezer days derivatives ∨ accepted Person.akiva days derivatives) ↔ days := by
  unfold offered accepted at *
  grind

theorem changingTheDerivativeRule (days : Prop) (derivatives : Prop) : accepted Person.akiva days derivatives ↔ offered Person.eliezer days (¬derivatives) := by
  unfold offered accepted at *
  grind

end Talmud.SelectiveAcceptance
