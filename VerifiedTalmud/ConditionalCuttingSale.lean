import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 19b:15. Yehuda permits sale on condition of cutting alongside the ordinary sale after cutting.
MODEL: Test the timing distinction for attached produce, assuming an effective condition and ignoring later breach.
-/
namespace Talmud.ConditionalCuttingSale
open Catalog

def test (v : Person) (broad condition : Prop) (sale cut : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (cut≤sale ∨ broad ∧ condition)

theorem criterion (c : Prop) (s t : Nat) :
    test «rabbi-yehudah-b-ilai» True c s t ∧ ¬test «rabbi-yehudah-b-ilai» False c s t ↔ c ∧ s<t := by
  simp [test] at * <;> grind

theorem boundary (s t : Nat) :
    (test «rabbi-yehudah-b-ilai» True True s t ↔ test «rabbi-yehudah-b-ilai» True False s t) ↔ t≤s := by
  simp [test] at * <;> grind

end Talmud.ConditionalCuttingSale
