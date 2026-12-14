import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:10:6. Rabbi Immi and his colleague offer different readings of encouragement during the sabbatical year.
MODEL: Do not assign either side. For speech to a gentile order bare greeting, wish of success and proposed later lease by increasing strength. Assume weaker forms included. Do not extend the rule to Jewish workers.
-/
namespace Talmud.SabbaticalGreetingStrength
open Catalog

def test (v : Person) (u : Prop) (n : Nat) := v=«rabbi-ammi» ∧ (n≤2 ∧ (u → n≤1))

theorem criterion (n : Nat) :
    test «rabbi-ammi» False n ∧ ¬test «rabbi-ammi» True n ↔ n=2 := by
  simp [test] at * <;> grind

theorem boundary (n m : Nat) (h : test «rabbi-ammi» False n) (k : ¬test «rabbi-ammi» True n) (q : m<n) :
    test «rabbi-ammi» True m ∧ test «rabbi-ammi» False m := by
  simp [test] at * <;> grind

end Talmud.SabbaticalGreetingStrength
