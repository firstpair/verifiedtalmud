import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 32b:12-14. Rabbi Yohanan’s reading needs the short interval rule for mixed as well as matching statements.
MODEL: Compare an extension to both pair types against restricting the rule to two denials, with one common time bound.
-/
namespace Talmud.PairedDenialRetraction
open Catalog

def test (v : Person) (e m : Prop) (d t : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (d≤t ∧ (e ∨ ¬m))

theorem criterion (m : Prop) (d t : Nat) :
    test «rabbi-yochanan-b-napacha» True m d t ∧ ¬test «rabbi-yochanan-b-napacha» False m d t ↔ m ∧ d≤t := by
  simp [test] at * <;> grind

theorem boundary (d t k : Nat) (q : test «rabbi-yochanan-b-napacha» True True d t) :
    ¬test «rabbi-yochanan-b-napacha» True True (d+k) t ↔ t-d<k := by
  simp [test] at * <;> grind

end Talmud.PairedDenialRetraction
