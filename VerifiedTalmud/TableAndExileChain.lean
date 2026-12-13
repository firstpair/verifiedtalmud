import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 104a:10. Rabbi Shimon ben Elazar links the boast, the request for a sign, the meal and exile.
MODEL: Read the narrative links as forward implications in this account only. Do not assume converses or a general historical law.
-/
namespace Talmud.TableAndExileChain
open Catalog

def test (v : Person) (b s m e : Prop) := v=«rabbi-shimon-b-elazar» ∧ ((b → s) ∧ (s → m) ∧ (m → e))

theorem criterion (b s m e : Prop) (q : test «rabbi-shimon-b-elazar» b s m e) :
    (b → m ∧ e) ∧ (¬e → ¬s ∧ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (b s m e : Prop) (q : test «rabbi-shimon-b-elazar» b s m e) :
    test «rabbi-shimon-b-elazar» b (¬s) m e ↔ ¬b ∧ m := by
  simp [test] at * <;> grind

end Talmud.TableAndExileChain
