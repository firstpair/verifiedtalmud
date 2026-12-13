import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:4:4. Rabbi Yoḥanan attributes the timing distinction to Rabbi Menahem son of Rabbi Yose. The Sages allow remaining after remarriage either way.
MODEL: One witness on each side. Compare only remaining after remarriage and exclude simultaneous events.
-/
namespace Talmud.OpposingWitnessDates
open Catalog

def test (v : Person) (attributed : Person) (marriage objection : Nat) := v=«rabbi-yochanan-b-napacha» ∧ attributed=«rabbi-menahem-b-r-yose» ∧ marriage<objection

theorem difference (m o : Nat) (h : m≠o) :
    ¬test «rabbi-yochanan-b-napacha» «rabbi-menahem-b-r-yose» m o ↔ o<m := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-menahem-b-r-yose»] at * <;> omega

theorem delay (m o k : Nat) (h : o<m) :
    test «rabbi-yochanan-b-napacha» «rabbi-menahem-b-r-yose» m (o+k) ↔ m-o<k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-menahem-b-r-yose»] at * <;> omega

end Talmud.OpposingWitnessDates
