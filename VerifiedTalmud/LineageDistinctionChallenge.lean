import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 14b:2-5. The report in Rabbi Meir’s name distinguishes uncertain priestly status while the Gemara questions reliance on biblical disqualification.
MODEL: A classifier excludes by a common biblical feature b or recognition when enabled r. Assume mamzer status is recognized and let c vary recognition of uncertain ḥalal status to test the rationale.
-/
namespace Talmud.LineageDistinctionChallenge
open Catalog

def test (v w : Person) (b r m : Prop) := v=«rabbi-shimon-b-elazar» ∧ w=«rabbi-meir» ∧ (b ∨ (r ∧ m))

theorem criterion (b r : Prop) :
    test «rabbi-shimon-b-elazar» «rabbi-meir» b r True ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-meir» b r False ↔ ¬b ∧ r := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-meir»] at * <;> grind

theorem boundary (b r c : Prop) (h : test «rabbi-shimon-b-elazar» «rabbi-meir» b r True) :
    (test «rabbi-shimon-b-elazar» «rabbi-meir» b r c ↔ c ∨ b) ∧ (¬test «rabbi-shimon-b-elazar» «rabbi-meir» b r c → r ∧ ¬c) := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-meir»] at * <;> grind

end Talmud.LineageDistinctionChallenge
