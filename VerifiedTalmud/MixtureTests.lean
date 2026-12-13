import VerifiedTalmud.Catalog

namespace Talmud.MixtureTests
open Catalog
set_option autoImplicit false

def passes (p : Person) (visual same taste majority appearance : Bool) :=
  if p = «rava» && visual then appearance else if same then majority else taste

theorem independent (t m a : Bool) :
    (∀ v s, passes «rava» v s t m a = t) ↔ t = m ∧ m = a := by
  cases t <;> cases m <;> cases a <;> decide

theorem majority_alone :
    ∃ v s t a, passes «rava» v s t true a = false ∧
      passes «rava» v s (!t) true a = true :=
  ⟨false,false,false,false,by decide⟩

end Talmud.MixtureTests
