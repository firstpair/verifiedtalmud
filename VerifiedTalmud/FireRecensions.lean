import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 85b:13-14. Rav Ḥanina of Sura applies Ulla’s condition to the later clause, implying the earlier one a fortiori.
MODEL: Represent acceptance of the exception in each clause. The reverse inference is left open.
-/
namespace Talmud.FireRecensions
open Catalog

def test (v : Person) (authority : Person) (earlier later : Prop) := v=«rav-hanina-from-sura» ∧ authority=«ulla» ∧ (later → earlier)

theorem pressure (e l : Prop) (h : test «rav-hanina-from-sura» «ulla» e l) (k : l) :
    e ∧ ¬test «rav-hanina-from-sura» «ulla» False l := by
  simp [test,«rav-hanina-from-sura»,«ulla»] at * <;> grind

theorem converse (e : Prop) :
    (test «rav-hanina-from-sura» «ulla» e True ∧ test «rav-hanina-from-sura» «ulla» e False) ↔ e := by
  simp [test,«rav-hanina-from-sura»,«ulla»] at * <;> grind

end Talmud.FireRecensions
