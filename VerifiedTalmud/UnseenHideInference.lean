import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 103b:13-14. Rabbi Akiva draws a conclusion from Rabbi Hanina’s lack of observation and the Sages dispute its force.
MODEL: Test whether a contrary case can coexist with no sightings under hypothetical complete observation of the relevant class. No completeness attributed to the witness.
-/
namespace Talmud.UnseenHideInference
open Catalog

def test (v w : Person) (c s o : Prop) := v=«rabbi-akiva» ∧ w=«rabbi-hanina-segan-hakohanim» ∧ ((c ∧ s → o))

theorem criterion (c s : Prop) :
    ¬test «rabbi-akiva» «rabbi-hanina-segan-hakohanim» c s False ↔ c ∧ s := by
  simp [test,«rabbi-akiva»,«rabbi-hanina-segan-hakohanim»] at * <;> grind

theorem boundary (c o : Prop) :
    test «rabbi-akiva» «rabbi-hanina-segan-hakohanim» c True o ∧ test «rabbi-akiva» «rabbi-hanina-segan-hakohanim» c False o ↔ ¬c ∨ o := by
  simp [test,«rabbi-akiva»,«rabbi-hanina-segan-hakohanim»] at * <;> grind

end Talmud.UnseenHideInference
