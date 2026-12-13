import VerifiedTalmud.Catalog

namespace Talmud.RescueReasons
open Catalog
set_option autoImplicit false

def explains (a b : Person) (abroad subject : Prop) :=
  a = «mordekhai» ∧ b = «esther» ∧ (abroad ∨ subject)

theorem change (a s : Prop) :
    (explains «mordekhai» «esther» a s ∧ ¬explains «mordekhai» «esther» False s) ↔ a ∧ ¬s := by
  have distinct : «mordekhai» ≠ «esther» := by decide
  unfold explains at *
  grind

theorem underdetermined : explains «mordekhai» «esther» True False ∧
    explains «mordekhai» «esther» False True ∧ ¬explains «mordekhai» «esther» False False := by
  have distinct : «mordekhai» ≠ «esther» := by decide
  unfold explains at *
  grind

end Talmud.RescueReasons
