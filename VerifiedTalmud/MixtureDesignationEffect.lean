import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 142b:1-2. Shimon ben Elazar permits mental designation to eat elsewhere. The Gemara construes Yehuda’s license to lift the portion as going further.
MODEL: Model the English reconciliation in the stated one-in-101 mixture. Compare sufficient designation with a hypothetical rule requiring lifting too.
-/
namespace Talmud.MixtureDesignationEffect
open Catalog

def test (v : Person) (strict designated lifted elsewhere : Prop) := (v=«rabbi-yehudah-b-ilai» ∨ v=«rabbi-shimon-b-elazar») ∧ designated ∧ elsewhere ∧ (¬strict ∨ lifted)

theorem criterion (d l e : Prop) :
    test «rabbi-yehudah-b-ilai» False d l e ∧ test «rabbi-shimon-b-elazar» False d l e ∧ ¬test «rabbi-yehudah-b-ilai» True d l e ↔ d ∧ e ∧ ¬l := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (d e : Prop) :
    (∀ l : Prop, test «rabbi-yehudah-b-ilai» False d l e ∧ test «rabbi-shimon-b-elazar» False d l e) ↔ d ∧ e := by
  constructor
  · intro h
    simpa [test,«rabbi-yehudah-b-ilai»,«rabbi-shimon-b-elazar»] using h False
  · intro h l
    simp [test,«rabbi-yehudah-b-ilai»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.MixtureDesignationEffect
