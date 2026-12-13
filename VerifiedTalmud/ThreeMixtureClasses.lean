import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 77a:12-13. Rabbi Yehuda reports agreement on two classes and a dispute about a mixture involving blemished animals. Rabbi Eliezer accepts the latter.
MODEL: Tally independent lots in the commonly accepted, commonly excluded and disputed classes on this report only.
-/
namespace Talmud.ThreeMixtureClasses
open Catalog

def test (v : Person) (agreed barred disputed total selected : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ total=agreed+barred+disputed ∧ selected=agreed+disputed

theorem criterion (a b d t s : Nat) (h : test «rabbi-eliezer-b-hyrcanus» a b d t s) :
    s-a=d ∧ t-s=b := by
  simp [test] at * <;> grind

theorem boundary (a b d t s : Nat) (h : test «rabbi-eliezer-b-hyrcanus» a b d t s) :
    s-a>t-s ↔ d>b := by
  simp [test] at * <;> grind

end Talmud.ThreeMixtureClasses
