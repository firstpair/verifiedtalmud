import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 29a:3-7. Rav Yosef’s defense places the dispute in unavoidable loss. Rabbi Tarfon counts permission to use as use.
MODEL: Hold permissions fixed and count ordinary and unavoidable losses in the suggested explanation.
-/
namespace Talmud.FinderExposure
open Catalog

def test (v : Person) (ordinary forced : Nat) := ordinary+(if v=«rabbi-tarfon» then forced else 0)

theorem gap (o f : Nat) :
    test «rabbi-tarfon» o f-test «rabbi-akiva» o f=f := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> omega

theorem recover (a b c d : Nat) (h : test «rabbi-tarfon» a b=test «rabbi-tarfon» c d) :
    test «rabbi-akiva» a b=test «rabbi-akiva» c d ↔ b=d := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> omega

end Talmud.FinderExposure
