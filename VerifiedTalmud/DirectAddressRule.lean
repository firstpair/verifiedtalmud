import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:1:5. Rav requires the second-person form and Shmuel does not. Rav also requires kingship.
MODEL: Hold the kingship condition fixed for comparison without assigning it independently to Shmuel.
-/
namespace Talmud.DirectAddressRule
open Catalog

def test (v : Person) (kingdom address : Prop) := kingdom ∧ ((v=«rav» ∧ address) ∨ v=«shmuel-(amora)»)

theorem criterion (k a : Prop) :
    test «shmuel-(amora)» k a ∧ ¬test «rav» k a ↔ k ∧ ¬a := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (k a : Prop) :
    (¬test «shmuel-(amora)» k a ∧ test «rav» True a) ↔ ¬k ∧ a := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DirectAddressRule
