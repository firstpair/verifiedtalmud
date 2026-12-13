import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 57b:14. Rabbi Yose ben HaMeshullam cites survival. Rabbi Shimon ben Elazar objects that the subject survived in summer but died as cold weather passed over him.
MODEL: Model the report and reply by a summer observation and a later endpoint in the cold season. A horizon at or after the endpoint is not covered. No biological claim.
-/
namespace Talmud.SeasonalCounterexample
open Catalog

def test (v : Person) (summer cold endpoint horizon : Nat) := summer<cold ∧ cold≤endpoint ∧ (v=«rabbi-yose-b-hameshullam» ∧ horizon≤summer ∨ v=«rabbi-shimon-b-elazar» ∧ endpoint≤horizon)

theorem criterion (s c e d : Nat) (h : test «rabbi-yose-b-hameshullam» s c e d) :
    ¬test «rabbi-shimon-b-elazar» s c e d ∧ d<e := by
  simp [test,«rabbi-yose-b-hameshullam»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (s c e t : Nat) (h : s<c) (k : c≤e) :
    ¬test «rabbi-yose-b-hameshullam» s c e t ∧ ¬test «rabbi-shimon-b-elazar» s c e t ↔ s<t ∧ t<e := by
  simp [test,«rabbi-yose-b-hameshullam»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.SeasonalCounterexample
