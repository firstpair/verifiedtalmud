import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 11b:8. The two Dimi reports exchange Akko and Ein Bekhi for the market and the second added site.
MODEL: Compare the primary pair of readings without resolving the variant name for the second site. Use a Boolean place choice within the two towns.
-/
namespace Talmud.EstablishedSitesVariant
open Catalog

def test (v : Person) (market akko : Prop) := v=«rav-dimi» ∧ (market ↔ ¬akko) ∨ v=«rav-dimi-of-nehardea» ∧ (market ↔ akko)

theorem criterion (m a : Prop) :
    (test «rav-dimi» m a ↔ test «rav-dimi-of-nehardea» m (¬a)) ∧ ¬(test «rav-dimi» m a ∧ test «rav-dimi-of-nehardea» m a) := by
  simp [test,«rav-dimi»,«rav-dimi-of-nehardea»] at * <;> grind

theorem boundary (a : Prop) :
    (test «rav-dimi» True a ∨ test «rav-dimi» False a) ∧ (test «rav-dimi-of-nehardea» True a ∨ test «rav-dimi-of-nehardea» False a) := by
  simp [test,«rav-dimi»,«rav-dimi-of-nehardea»] at * <;> grind

end Talmud.EstablishedSitesVariant
