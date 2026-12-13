import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 6b:1-2. Rabbi Natan explains Rabbi Akiva’s next darker shade as wool and not lime.
MODEL: Model the proposed descending order with increasing rank for darker colors. Assume strict ranks and an immediate next place after the leading shade. Do not assign physical color values.
-/
namespace Talmud.WoolBeforeLime
open Catalog

def test (v w : Person) (a b l : Nat) := v=«rabbi-natan-habavli» ∧ w=«rabbi-akiva» ∧ (b=a+1 ∧ b<l)

theorem criterion (a b l : Nat) (q : test «rabbi-natan-habavli» «rabbi-akiva» a b l) :
    a+2≤l ∧ ¬test «rabbi-natan-habavli» «rabbi-akiva» a l b := by
  simp [test,«rabbi-natan-habavli»,«rabbi-akiva»] at * <;> grind

theorem boundary (a b l k : Nat) (q : test «rabbi-natan-habavli» «rabbi-akiva» a b l) :
    test «rabbi-natan-habavli» «rabbi-akiva» a b (l-k) ↔ k<l-b := by
  simp [test,«rabbi-natan-habavli»,«rabbi-akiva»] at * <;> grind

end Talmud.WoolBeforeLime
