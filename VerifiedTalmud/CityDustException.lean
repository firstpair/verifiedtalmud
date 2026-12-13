import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 89a:11-13. Zeiri distinguishes attached soil while Rava appeals to performance of a commandment not counting as benefit.
MODEL: Compare the two specific replies. Let d distinguish soil needing detachment from already gathered material and m a use purely for the commandment. Test escape from the stated benefit objection.
-/
namespace Talmud.CityDustException
open Catalog

def test (v : Person) (d m : Prop) := d ∨ (v=«rava» ∧ m)

theorem criterion (d m : Prop) :
    test «rava» d m ∧ ¬test «zeiri» d m ↔ m ∧ ¬d := by
  simp [test,«zeiri»,«rava»] at * <;> grind

theorem boundary (m : Prop) :
    (test «zeiri» True m ∧ ¬test «zeiri» False m) ∧ ((test «rava» True m ↔ test «rava» False m) ↔ m) := by
  simp [test,«zeiri»,«rava»] at * <;> grind

end Talmud.CityDustException
