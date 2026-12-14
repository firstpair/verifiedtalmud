import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 7a:9-10. Rabbi Yohanan and Reish Lakish differ on rejection of the day’s atonement.
MODEL: Take a pending case and later return as fixed. Test whether the intervening day clears this obligation, tracking rejection at that time.
-/
namespace Talmud.RejectedAtonementDispute
open Catalog

def test (v : Person) (r d : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (d ↔ ¬r) ∨ v=«rabbi-shimon-b-lakish» ∧ d

theorem criterion (r d : Prop) :
    ¬(test «rabbi-yochanan-b-napacha» r d ↔ test «rabbi-shimon-b-lakish» r d) ↔ r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (r d : Prop) (q : test «rabbi-yochanan-b-napacha» r d) :
    (test «rabbi-shimon-b-lakish» r d ↔ ¬r) ∧ (test «rabbi-shimon-b-lakish» r (¬d) ↔ r) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RejectedAtonementDispute
