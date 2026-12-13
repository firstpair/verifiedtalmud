import VerifiedTalmud.Catalog

namespace Talmud.KoyException
open Catalog

/- SOURCE: Keritot 18a:7.
MODELING: Rava adduces Eliezer's ruling. Represent the example as a doubt without an established prohibition and the disputed requirement as necessary only. -/

def ruling (p : Person) (doubt : Prop) (established : Prop) (owed : Prop) := p=Person.eliezer ∧ doubt ∧ ¬established ∧ owed

def necessity (established : Prop) (owed : Prop) := owed → established

theorem objectionSucceedsLocally (doubt : Prop) (established : Prop) (owed : Prop) : doubt → ¬established → (¬necessity established owed ↔ ruling Person.eliezer doubt established owed) := by
  unfold ruling necessity at *
  grind

theorem replyByRestriction (doubt : Prop) (established : Prop) (owed : Prop) : ruling Person.eliezer doubt established owed → ¬necessity established owed ∧ ((owed ∧ ¬doubt) → established) := by
  unfold ruling necessity at *
  grind

end Talmud.KoyException
