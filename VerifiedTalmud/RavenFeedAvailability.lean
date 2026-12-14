import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 18:1:9. Rabban Shimon ben Gamliel treats possession as decisive in the absence of a market.
MODEL: Flags encode possession and market presence. Compare the Sages’ market test only for the three explicit pairs, excluding absent possession with market presence.
-/
namespace Talmud.RavenFeedAvailability
open Catalog

def test (v : Person) (p m s : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (((m → p) ∧ (s ∧ m ∨ ¬s ∧ p)))

theorem criterion (p m : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» p m False ∧ ¬test «rabban-shimon-b-gamliel-(ii)» p m True ↔ p ∧ ¬m := by
  simp [test] at * <;> grind

theorem boundary (p m : Prop) (h : m → p) :
    (test «rabban-shimon-b-gamliel-(ii)» p m False ↔ test «rabban-shimon-b-gamliel-(ii)» p m True) ↔ (p ↔ m) := by
  simp [test] at * <;> grind

end Talmud.RavenFeedAvailability
