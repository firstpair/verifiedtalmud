import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 13b:7. Rabbi Yehuda has the priest leave at the news while Rabbi Yose permits completion.
MODEL: Compare the ordinary priest in the cited baraita without extending the ruling to the High Priest. Model one bounded service.
-/
namespace Talmud.MidserviceMourning
open Catalog

def test (v : Person) (news finish leave : Nat) := news≤finish ∧ ((v=«rabbi-yehudah-b-ilai» ∧ leave=news) ∨ (v=«rabbi-yose-b-chalafta» ∧ leave=finish))

theorem criterion (n f a b : Nat) (h : test «rabbi-yehudah-b-ilai» n f a) (k : test «rabbi-yose-b-chalafta» n f b) :
    b-a=f-n ∧ (a=b ↔ n=f) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (n f a b x : Nat) (h : test «rabbi-yehudah-b-ilai» n f a) (k : test «rabbi-yose-b-chalafta» n f b) :
    test «rabbi-yehudah-b-ilai» (n+x) f (a+x) ∧ test «rabbi-yose-b-chalafta» (n+x) f b ↔ x≤f-n := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.MidserviceMourning
