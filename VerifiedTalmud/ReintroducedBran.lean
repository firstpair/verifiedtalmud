import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:3:1-4. Bar Lolita reports the view that the returned-bran rule is common ground. The mishna measures five quarters and distinguishes the normal mixture.
MODEL: Count grain and retained bran in quarters. Returned bran does not help reach five. Compare with counting the whole mixture.
-/
namespace Talmud.ReintroducedBran
open Catalog

def test (v : Person) (grain retained restored : Nat) := v=«bar-lolita» ∧ 5≤grain+retained ∧ 5≤grain+retained+restored

theorem criterion (g r b : Nat) :
    (5≤g+r+b ∧ ¬test «bar-lolita» g r b) ↔ g+r<5 ∧ 5-(g+r)≤b := by
  simp [test] at * <;> grind

theorem boundary (g r b k : Nat) (h : k≤r) (t : test «bar-lolita» g r b) :
    ¬test «bar-lolita» g (r-k) (b+k) ↔ g+r-5<k := by
  simp [test] at * <;> grind

end Talmud.ReintroducedBran
