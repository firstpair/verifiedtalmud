import VerifiedTalmud.Catalog

namespace Talmud.ProductSanctity
open Catalog
set_option autoImplicit false

inductive Dedication where | inherent | altarValue | upkeep

def misuse (p : Person) (d : Dedication) :=
  p = «rav-pappa» ∧ d ≠ .inherent

def altar (d : Dedication) := d ≠ .upkeep

theorem insufficient :
    ¬∃ f : Prop → Prop, ∀ d, misuse «rav-pappa» d ↔ f (altar d) := by
  rintro ⟨f,h⟩
  have a := h .inherent
  have b := h .altarValue
  simp [misuse,altar] at a b
  contradiction

theorem informative_pair (x y : Dedication) :
    ((altar x ↔ altar y) ∧ (misuse «rav-pappa» x ↔ misuse «rav-pappa» y)) ↔
    x = y := by
  cases x <;> cases y <;> simp [altar,misuse]

theorem maintenance_not_forced :
    misuse «rav-pappa» .altarValue ∧ altar .altarValue ∧
    misuse «rav-pappa» .upkeep ∧ ¬altar .upkeep := by simp [misuse,altar]

end Talmud.ProductSanctity
