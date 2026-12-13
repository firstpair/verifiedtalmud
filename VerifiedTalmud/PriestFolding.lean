import VerifiedTalmud.Catalog

namespace Talmud.PriestFolding
open Catalog
set_option autoImplicit false

def admits (p : Person) (handful broken : Prop) :=
  p = «shimon-bar-yochai» ∧ (¬handful → ¬broken)

theorem aggregate (a b x y : Prop) (h : admits «shimon-bar-yochai» a x) (j : admits «shimon-bar-yochai» b y) :
    admits «shimon-bar-yochai» (a ∨ b) (x ∨ y) := by
  unfold admits at *
  grind

theorem aggregateTooWeak : admits «shimon-bar-yochai» (False ∨ True) (True ∨ False) ∧ ¬admits «shimon-bar-yochai» False True := by
  unfold admits at *
  grind

end Talmud.PriestFolding
