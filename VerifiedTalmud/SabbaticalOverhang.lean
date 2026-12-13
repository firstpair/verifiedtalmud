import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 42a:3. Rabbi Yoḥanan and Reish Lakish permit overhanging fruit in the seventh year but still exclude entry.
MODEL: Assume the vow preceded the year. Test only these two acts up to the end of the seventh year.
-/
namespace Talmud.SabbaticalOverhang
open Catalog

def test (v : Person) (seventh entry : Prop) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish») ∧ seventh ∧ ¬entry

theorem criterion (s e : Prop) :
    (test «rabbi-yochanan-b-napacha» s e ∧ ¬test «rabbi-shimon-b-lakish» False e) ↔ s ∧ ¬e := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s : Prop) (h : test «rabbi-yochanan-b-napacha» s False) :
    test «rabbi-shimon-b-lakish» s False ∧ ¬test «rabbi-shimon-b-lakish» s True ∧ ¬test «rabbi-yochanan-b-napacha» s True := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SabbaticalOverhang
