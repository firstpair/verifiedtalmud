import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 4:4:2. Rabban Shimon ben Gamliel equates taking possession with redemption.
MODEL: Compare a hypothetical delayed redemption date against the stated immediate transition.
-/
namespace Talmud.TithePossessionInstant
open Catalog

def test (v : Person) (p d t : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (p≤t ∧ t<p+d)

theorem criterion (p d t : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» p d t) :
    0<d ∧ t-p<d := by
  simp [test] at * <;> grind

theorem boundary (p d : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» p d p ↔ 0<d := by
  simp [test] at * <;> grind

end Talmud.TithePossessionInstant
