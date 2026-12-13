import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 23a:15-16. The reconciliation treats Rabbi Yehuda’s shared exemption as incomplete rather than exclusive, unlike Rabbi Meir.
MODEL: The two grounds represent the first and second conditions in the baraita. Test only whether exemption applies, not the penalty.
-/
namespace Talmud.SharedExemptionScope
open Catalog

def test (v : Person) (f a b : Prop) := (v=«rabbi-yehudah-b-ilai» ∧ (a ∨ f ∧ b)) ∨ (v=«rabbi-meir» ∧ a)

theorem criterion (f a b : Prop) :
    test «rabbi-yehudah-b-ilai» f a b ∧ ¬test «rabbi-meir» f a b ↔ f ∧ ¬a ∧ b := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-yehudah-b-ilai» True a b ↔ test «rabbi-meir» True a b) ↔ (a ∨ ¬b) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-meir»] at * <;> grind

end Talmud.SharedExemptionScope
