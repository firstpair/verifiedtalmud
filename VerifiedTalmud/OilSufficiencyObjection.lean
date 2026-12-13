import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 11b:7. Rabbi Yose challenges Rabbi Yehuda’s boiling account on the ground that the oil would not suffice even for coating.
MODEL: Model the objection with stock s, coating requirement c and boiling requirement b. Assume boiling needs at least as much oil. Exclude the separate water proposal and any later answers.
-/
namespace Talmud.OilSufficiencyObjection
open Catalog

def test (v w : Person) (s c b : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-yose-b-chalafta» ∧ (s<c ∧ c≤b)

theorem criterion (s c b : Nat) (q : test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» s c b) :
    s<b ∧ b-s=(c-s)+(b-c) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (s c b k : Nat) (q : test «rabbi-yehudah-b-ilai» «rabbi-yose-b-chalafta» s c b) :
    c≤s+k ∧ s+k<b ↔ c-s≤k ∧ k<b-s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.OilSufficiencyObjection
