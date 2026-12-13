import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 40a:10-11. Ulla’s inference about roe is answered by Rabbi Zeira’s distinction between production and external release.
MODEL: In the challenged category model the expert requirement as implying possible roe. External release implies production but internal development also suffices. Compare with the challenged inference from no release to no roe.
-/
namespace Talmud.RoeEvidenceChallenge
open Catalog

def test (v w : Person) (e r p i : Prop) := v=«ulla» ∧ w=«rav-zera» ∧ ((e → p) ∧ (p ↔ r ∨ i))

theorem criterion (e r p i : Prop) (q : test «ulla» «rav-zera» e r p i) (k : e) (h : ¬r) :
    i ∧ p ∧ ¬(p → r) := by
  simp [test,«ulla»,«rav-zera»] at * <;> grind

theorem boundary (e i : Prop) :
    test «ulla» «rav-zera» e False True i ↔ i := by
  simp [test,«ulla»,«rav-zera»] at * <;> grind

end Talmud.RoeEvidenceChallenge
