import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 23b:13. Rabbi Yehuda requires more than one witness. Rabbi Elazar distinguishes an uncontested claim.
MODEL: Compare external testimony only. Treat two qualified witnesses as sufficient here, with no countertestimony.
-/
namespace Talmud.PriestContest
open Catalog

def test (v : Person) (n : Nat) (challenge : Prop) := 2≤n ∨ (v=«rabbi-elazar-b-shamua» ∧ n=1 ∧ ¬challenge)

theorem difference (n : Nat) (c : Prop) :
    (test «rabbi-elazar-b-shamua» n c ∧ ¬test «rabbi-yehudah-b-ilai» n c) ↔ n=1 ∧ ¬c := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-shamua»] at * <;> grind

theorem extra (n : Nat) (c : Prop) :
    (test «rabbi-elazar-b-shamua» n c → test «rabbi-yehudah-b-ilai» (n+1) c) ∧ (test «rabbi-yehudah-b-ilai» n c → test «rabbi-elazar-b-shamua» n c) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-shamua»] at * <;> grind

end Talmud.PriestContest
