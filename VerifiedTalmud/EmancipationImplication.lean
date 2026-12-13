import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 38b:8-9. Rabba reports emancipation upon consecration and Rav Yosef upon abandonment. The Gemara extends the former a fortiori.
MODEL: The latter report leaves the monetary interpretation open. Encode commitments alone.
-/
namespace Talmud.EmancipationImplication
open Catalog

def test (v : Person) (dedicated abandoned : Prop) := abandoned ∧ (v=«rav-yosef-b-chiyya» ∨ dedicated)

theorem gap (d a : Prop) :
    (test «rav-yosef-b-chiyya» d a ∧ ¬test «rabbah-b-nachmani» d a) ↔ a ∧ ¬d := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem forcing (d a : Prop) (h : test «rav-yosef-b-chiyya» d a) :
    test «rabbah-b-nachmani» d a ↔ (a → d) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.EmancipationImplication
