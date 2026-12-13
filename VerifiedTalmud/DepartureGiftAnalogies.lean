import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 17a:7-10. Rabbi Meir’s five sela are reckoned three times while Rabbi Yehuda takes thirty from a different analogy.
MODEL: Compare capacity to fund the minima, assuming each portion can be supplied as necessary. No allocation constraint beyond the totals is inferred.
-/
namespace Talmud.DepartureGiftAnalogies
open Catalog

def test (v : Person) (b : Nat) := v=«rabbi-meir» ∧ 5+5+5≤b ∨ v=«rabbi-yehudah-b-ilai» ∧ 30≤b

theorem criterion (b : Nat) :
    test «rabbi-meir» b ∧ ¬test «rabbi-yehudah-b-ilai» b ↔ 15≤b ∧ b<30 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (b d : Nat) (h : test «rabbi-meir» b) (q : ¬test «rabbi-yehudah-b-ilai» b) :
    0<15-(b-15) ∧ (test «rabbi-yehudah-b-ilai» (b+d) ↔ 15-(b-15)≤d) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.DepartureGiftAnalogies
