import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 2:7:3. Rabbi and Rabbi Elazar son of Rabbi Shimon give different instructions upon impurity.
MODEL: Test the advice to stay silent when another portion can be fetched from ordinary stores, assuming it was not specially reaped and no dedicated replacement remains.
-/
namespace Talmud.OmerReserveGrain
open Catalog

def test (v : Person) (a r : Prop) := v=«rabi» ∧ ¬(a ∧ r) ∨ v=«rabbi-elazar-b-shimon»

theorem criterion (a r : Prop) :
    (test «rabi» a r ↔ test «rabbi-elazar-b-shimon» a r) ↔ (a → ¬r) := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (a r : Prop) :
    ¬test «rabi» a r ∧ test «rabbi-elazar-b-shimon» a r ↔ a ∧ r := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.OmerReserveGrain
