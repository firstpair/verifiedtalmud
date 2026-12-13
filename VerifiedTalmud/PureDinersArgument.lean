import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:5:4. Rabbi Hila points to absence of impure contact and availability of pure diners.
MODEL: Test those two grounds alone. Further objections about officiants remain pending.
-/
namespace Talmud.PureDinersArgument
open Catalog

def test (v : Person) (contact : Prop) (total unfit : Nat) := v=«rabbi-ila-jerusalem» ∧ ¬contact ∧ unfit<total

theorem criterion (t u : Nat) (h : u≤t) :
    test «rabbi-ila-jerusalem» False t u ↔ 0<t-u := by
  simp [test] at * <;> grind

theorem boundary (t u a b : Nat) (h : u≤t) (k : b≤a) :
    test «rabbi-ila-jerusalem» False (t+a) (u+b) ↔ test «rabbi-ila-jerusalem» False t u ∨ test «rabbi-ila-jerusalem» False a b := by
  simp [test] at * <;> grind

end Talmud.PureDinersArgument
