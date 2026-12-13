import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 11a:7-8. The two unnamed assignments of Rav Aḥa and Ravina are aligned with Reish Lakish and Rabbi Yoḥanan.
MODEL: Test whether a report of karet agrees with an underlying position. No allocation of the unnamed sides.
-/
namespace Talmud.UnorderedReports
open Catalog

def test (v : Person) (karet : Prop) := karet ↔ v=«rabbi-shimon-b-lakish»

theorem exclusive (k : Prop) :
    (test «rabbi-shimon-b-lakish» k ↔ ¬test «rabbi-yochanan-b-napacha» k) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem pair (k l : Prop) (h : test «rabbi-shimon-b-lakish» k) (p : test «rabbi-yochanan-b-napacha» l) :
    ¬(k ↔ l) ∧ ¬test «rabbi-yochanan-b-napacha» k := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.UnorderedReports
