import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:4:2. Rabbi Yoḥanan in Rabbi Yannai’s name applies all the listed impurity chains to teruma while distinguishing Sanctuary entry.
MODEL: Use only the stated chains of two through four with one evening endpoint each. Count seven-day statuses separately from that endpoint.
-/
namespace Talmud.TerumaChainCounts
open Catalog

def test (v : Person) (n s e : Nat) := (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-yannai») ∧ 2≤n ∧ n≤4 ∧ s+1=n ∧ e=1

theorem criterion (n s e : Nat) (h : test «rabbi-yochanan-b-napacha» n s e) :
    s+e=n ∧ 1≤s ∧ s≤3 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

theorem boundary (n s e a b c : Nat) (h : test «rabbi-yochanan-b-napacha» n s e) (q : test «rabbi-yannai» a b c) :
    n-a=s-b ∧ e=c := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yannai»] at * <;> grind

end Talmud.TerumaChainCounts
