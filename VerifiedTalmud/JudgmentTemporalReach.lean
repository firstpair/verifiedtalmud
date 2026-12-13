import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 45b:4. Rabbi Shimon bar Yohai describes successive temporal scopes with his son and then Jotham son of Uzziah.
MODEL: Represent creation as time zero and assume the times considered lie within world history. The names select cumulative stages rather than powers of the additional people acting alone.
-/
namespace Talmud.JudgmentTemporalReach
open Catalog

def test (v : Person) (b n t : Nat) := b≤n ∧ (v=«shimon-bar-yochai» ∧ b≤t ∧ t≤n ∨ v=«rabbi-elazar-b-shimon» ∧ t≤n ∨ v=«yotam»)

theorem criterion (b n t : Nat) (q : b≤n) :
    test «rabbi-elazar-b-shimon» b n t ∧ ¬test «shimon-bar-yochai» b n t ↔ t<b := by
  simp [test,«shimon-bar-yochai»,«rabbi-elazar-b-shimon»,«yotam»] at * <;> grind

theorem boundary (b n t : Nat) (q : test «yotam» b n t) :
    ¬test «rabbi-elazar-b-shimon» b n t ↔ n<t ∧ ¬test «shimon-bar-yochai» b n t := by
  simp [test,«shimon-bar-yochai»,«rabbi-elazar-b-shimon»,«yotam»] at * <;> grind

end Talmud.JudgmentTemporalReach
