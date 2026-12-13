import VerifiedTalmud.Catalog

namespace Talmud.InformalRefusal
open Catalog
set_option autoImplicit false

def caseFor (p : Person) (g h r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ g ∧ r ∨ p=«rabbi-yose-b-yehudah» ∧ h ∧ r

theorem gap (g h r : Prop) : caseFor «rabbi-yehudah-b-ilai» g h r ∧ ¬caseFor «rabbi-yose-b-yehudah» g h r ↔ g ∧ r ∧ ¬h := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-yehudah» := by decide
  unfold caseFor at *
  grind

theorem anyCase (g h r : Prop) : caseFor «rabbi-yehudah-b-ilai» g h r ∨ caseFor «rabbi-yose-b-yehudah» g h r ↔ (g ∨ h) ∧ r := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-yehudah» := by decide
  unfold caseFor at *
  grind

end Talmud.InformalRefusal
