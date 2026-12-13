import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 6b:6. Resh Lakish proposes an apparently accidental loss to address both the gift and hostility concerns.
MODEL: Model only the proposed reasoning. Treat retention as yielding thanks and deliberate visible rejection as provoking hostility.
-/
namespace Talmud.FestivalCoinDilemma
open Catalog

def test (v : Person) (r d a : Prop) := v=«rabbi-shimon-b-lakish» ∧ (¬r ∧ ¬(d ∧ ¬a))

theorem criterion (r d a : Prop) (h : d) :
    test «rabbi-shimon-b-lakish» r d a ↔ ¬r ∧ a := by
  simp [test] at * <;> grind

theorem boundary (r d : Prop) :
    test «rabbi-shimon-b-lakish» r d True ∧ ¬test «rabbi-shimon-b-lakish» r d False ↔ ¬r ∧ d := by
  simp [test] at * <;> grind

end Talmud.FestivalCoinDilemma
