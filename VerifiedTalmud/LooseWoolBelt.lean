import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 9:4:5. Rabbi Zeira’s shoe instruction is distinguished from a loose wool belt over linen.
MODEL: Model the explanation by a continuing connection when pressure is removed. Only the indicated material combinations are compared.
-/
namespace Talmud.LooseWoolBelt
open Catalog

def test (v : Person) (u l d : Prop) := v=«rav-zera» ∧ (u ∧ l ∧ ¬d)

theorem criterion (u l d : Prop) :
    test «rav-zera» u l d ∧ ¬test «rav-zera» u l (¬d) ↔ u ∧ l ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (u l : Prop) :
    (test «rav-zera» u l True ↔ test «rav-zera» u l False) ↔ ¬u ∨ ¬l := by
  simp [test] at * <;> grind

end Talmud.LooseWoolBelt
