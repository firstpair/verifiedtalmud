import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 9:3:14. Rabbi Jonah reports Rabbi Hama’s destination maxim illustrated by Solomon’s secretaries.
MODEL: Use a single appointed place. Completion requires presence and in this narrative the relocation secures presence. Do not infer that any relocation suffices.
-/
namespace Talmud.SecretariesDestination
open Catalog

def test (v w : Person) (r p c : Prop) := v=«rabbi-yonah» ∧ w=«rabbi-hama-b-r-hanina» ∧ ((r → p) ∧ (c → p))

theorem criterion (r p c : Prop) (h : test «rabbi-yonah» «rabbi-hama-b-r-hanina» r p c) :
    (¬p → ¬r ∧ ¬c) ∧ (r → ¬test «rabbi-yonah» «rabbi-hama-b-r-hanina» True (¬p) c) := by
  simp [test,«rabbi-yonah»,«rabbi-hama-b-r-hanina»] at * <;> grind

theorem boundary (r p : Prop) :
    test «rabbi-yonah» «rabbi-hama-b-r-hanina» r p False ∧ ¬test «rabbi-yonah» «rabbi-hama-b-r-hanina» r p True ↔ ¬p ∧ ¬r := by
  simp [test,«rabbi-yonah»,«rabbi-hama-b-r-hanina»] at * <;> grind

end Talmud.SecretariesDestination
