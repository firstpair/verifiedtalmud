import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 27a:15-17. The account ascribed to Rava or Rabbi Yoḥanan places the two-path dispute in one person asking for both.
MODEL: Code the three modes distinctly. Do not export the inference to a case without a certain impurity.
-/
namespace Talmud.ProxyQuestion
open Catalog

def test (v : Person) (together proxy : Prop) := together ∨ (v=«rabbi-yose-b-chalafta» ∧ proxy)

theorem proxyOnly (t p : Prop) :
    (test «rabbi-yose-b-chalafta» t p ∧ ¬test «rabbi-yehudah-b-ilai» t p) ↔ p ∧ ¬t := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem consensus (t p : Prop) :
    (¬test «rabbi-yose-b-chalafta» t p ∧ ¬test «rabbi-yehudah-b-ilai» t p) ↔ ¬p ∧ ¬t := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ProxyQuestion
