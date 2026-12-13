import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 29b:12-14. The three opinions differ on annulment by one or two possible levirs.
MODEL: Compare stated outcomes before the special explanation involving maamar. Do not assume a common mechanism.
-/
namespace Talmud.VowAuthorityCount
open Catalog

def test (v : Person) (n : Nat) := 1≤n ∧ n≤2 ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ (v=«rabbi-yehoshua-b-hananyah» ∧ n=1))

theorem firstPair (n : Nat) :
    test «rabbi-eliezer-b-hyrcanus» n ∧ ¬test «rabbi-yehoshua-b-hananyah» n ↔ n=2 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»]; omega

theorem secondPair (n : Nat) :
    test «rabbi-yehoshua-b-hananyah» n ∧ ¬test «rabbi-akiva» n ↔ n=1 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> omega

end Talmud.VowAuthorityCount
