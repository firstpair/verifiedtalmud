import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 156a:13-14. Rav reads Abraham’s exchange as a denial that astrological predictions bind Israel.
MODEL: Use the case as a counterexample to necessitation. A prediction p of no heir from his body would preclude such an heir h if binding b. Treat the assurance as establishing h.
-/
namespace Talmud.AbrahamHoroscopeRefutation
open Catalog

def test (v w : Person) (p b h : Prop) := v=«rav» ∧ w=«abraham» ∧ ((p ∧ b → ¬h) ∧ h)

theorem criterion (p b : Prop) :
    test «rav» «abraham» p b True ↔ ¬p ∨ ¬b := by
  simp [test,«rav»,«abraham»] at * <;> grind

theorem boundary (b h : Prop) (q : test «rav» «abraham» True b h) :
    test «rav» «abraham» False b h ∧ ¬test «rav» «abraham» True True h ∧ ¬b := by
  simp [test,«rav»,«abraham»] at * <;> grind

end Talmud.AbrahamHoroscopeRefutation
