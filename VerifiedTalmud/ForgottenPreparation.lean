import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 130a:18. Rabbi Abba bar Rav Adda reports a forgotten preparation and a later Sabbath delivery.
MODEL: Compare intended prior delivery with actual delivery during the Sabbath. Use a half-open day interval, without generalizing permission from the incident.
-/
namespace Talmud.ForgottenPreparation
open Catalog

def test (v : Person) (planned start finish actual : Nat) := v=«rabbi-abba-b-adda» ∧ planned<start ∧ start≤actual ∧ actual<finish

theorem criterion (p s f a : Nat) (h : test «rabbi-abba-b-adda» p s f a) :
    a-p=(s-p)+(a-s) ∧ p<a := by
  simp [test] at * <;> grind

theorem boundary (p s f a k : Nat) (h : test «rabbi-abba-b-adda» p s f a) :
    test «rabbi-abba-b-adda» p (s+k) (f+k) a ↔ k≤a-s := by
  simp [test] at * <;> grind

end Talmud.ForgottenPreparation
