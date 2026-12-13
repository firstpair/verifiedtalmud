import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 24b:7. Rabbi Ammi restores the attribution through Rabbi Elazar to Rabbi Hoshaia of fourteen credited days for the day before Shavuot and the festival.
MODEL: Compare the credit with the two calendar days in the example. Test a later target without creating any additional rule.
-/
namespace Talmud.ShavuotMourningCredit
open Catalog

def test (v : Person) (authority : Person) (after target : Nat) := v=«rabbi-elazar-b-pedat» ∧ authority=«rabbi-oshaya» ∧ target≤14+after

theorem criterion (a t : Nat) :
    test «rabbi-elazar-b-pedat» «rabbi-oshaya» a t ∧ ¬t≤2+a ↔ 2+a<t ∧ t≤14+a := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-oshaya»] at * <;> grind

theorem boundary (a : Nat) :
    test «rabbi-elazar-b-pedat» «rabbi-oshaya» a 30 ↔ 16≤a := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-oshaya»] at * <;> grind

end Talmud.ShavuotMourningCredit
