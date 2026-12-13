import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 15a:1-3. Abba Shaul can distinguish the evening sequence from the morning by an exclusive term.
MODEL: Compare a shared-order premise with an evening-only restriction. Treat the lamps as last in the evening and let each flag denote incense after the corresponding lamp service.
-/
namespace Talmud.LampAnalogyTiming
open Catalog

def test (v : Person) (e m s : Prop) := v=«abba-shaul» ∧ (¬e ∧ (s → (m ↔ e)))

theorem criterion (e m s : Prop) (q : test «abba-shaul» e m s) (h : m) :
    ¬e ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (e m : Prop) :
    test «abba-shaul» e m False ∧ ¬test «abba-shaul» e m True ↔ ¬e ∧ m := by
  simp [test] at * <;> grind

end Talmud.LampAnalogyTiming
