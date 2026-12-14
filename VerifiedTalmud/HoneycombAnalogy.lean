import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 95a:4. Rabbi Elazar explains Rabbi Eliezer’s honeycomb liability by comparison with forest produce.
MODEL: Test a proposed rule transporting liability from forest produce to the honeycomb case under the analogy. Restrict to unwitting Sabbath acts.
-/
namespace Talmud.HoneycombAnalogy
open Catalog

def test (v w : Person) (f a h : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ ((f ∧ a → h))

theorem criterion (f a h : Prop) (s : test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» f a h) (p : f) (q : ¬h) :
    ¬a ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» f True h := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (f h : Prop) :
    test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» f False h ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» f True h ↔ f ∧ ¬h := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.HoneycombAnalogy
