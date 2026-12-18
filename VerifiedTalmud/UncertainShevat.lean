import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 15a:13-15. The Gemara answers the inference from Rabbi Akiva’s double tithe with uncertainty over Beit Hillel’s date.
MODEL: Compare possible tree-year assignments on positive dates in Shevat, assuming the two dates are one and fifteen. Model disagreement of assignments only.
-/
namespace Talmud.UncertainShevat
open Catalog

def test (v : Person) (day cutoff : Nat) := v=«rabbi-akiva» ∧ cutoff≤day

def attribution13 : List String := ["מתיב", "רב", "משרשיא", "מעשה", "בר'", "עקיבא", "שליקט", "אתרוג", "באחד", "בשבט", "ונהג", "בו", "ב'", "עשורין"]

def participant (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((attribution13.drop 0).take 3 = ["מתיב", "רב", "משרשיא"]) else
  false

theorem window (n : Nat) :
    (participant «rav-mesharshiya» = true) ∧
    (test «rabbi-akiva» n 1 ∧ ¬test «rabbi-akiva» n 15 ↔ 1≤n ∧ n≤14) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem underdetermined (a b : Nat) (h : 1≤a) (_k : 1≤b) :
    (participant «rav-mesharshiya» = true) ∧
    (test «rabbi-akiva» 1 a ∧ ¬test «rabbi-akiva» 1 b ↔ a=1 ∧ 1<b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.UncertainShevat
