import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 19a:15. Rav Yosef invokes Reish Lakish’s maxim to explain why judges from the house of David must also submit to judgment.
MODEL: Use accountability as a necessary condition of judicial authority, not a sufficient qualification.
-/
namespace Talmud.RoyalJurisdiction
open Catalog

def test (v : Person) (maxim : Person) (judges judged : Prop) := v=«rav-yosef-b-chiyya» ∧ maxim=«rabbi-shimon-b-lakish» ∧ (judges → judged)

theorem force (a b : Prop) (h : test «rav-yosef-b-chiyya» «rabbi-shimon-b-lakish» a b) (k : a) :
    b ∧ ¬test «rav-yosef-b-chiyya» «rabbi-shimon-b-lakish» a False := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem converse (b : Prop) :
    (test «rav-yosef-b-chiyya» «rabbi-shimon-b-lakish» True b ∧ test «rav-yosef-b-chiyya» «rabbi-shimon-b-lakish» False b) ↔ b := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.RoyalJurisdiction
