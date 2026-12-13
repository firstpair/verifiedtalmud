import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:3:3. Rabbi’s transmitted teaching pairs daily divine judgment of king and people with exclusion of ordinary judgment over the king.
MODEL: Follow the explicit Hebrew המלך וציבור נידונין לפניו בכל יום, compressed in the translation. Count one judgment for each subject per day, distinguishing earthly jurisdiction e for the king.
-/
namespace Talmud.DailyRoyalJudgment
open Catalog

def test (v : Person) (e : Prop) (d k p : Nat) := v=«rabi» ∧ (¬e ∧ k=d ∧ p=d)

theorem criterion (e : Prop) (d k p : Nat) (h : test «rabi» e d k p) :
    k+p=2*d ∧ (0<d → ¬e ∧ 0<k) := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) (d k p x : Nat) (h : test «rabi» e d k p) :
    test «rabi» e (d+x) (k+x) (p+x) ∧ (k+x)+(p+x)=k+p+2*x := by
  simp [test] at * <;> grind

end Talmud.DailyRoyalJudgment
