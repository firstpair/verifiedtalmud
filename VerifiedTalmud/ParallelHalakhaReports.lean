import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 60a:4. Rav Huna and Rav Giddel both report Rav’s adoption of the disqualifying view.
MODEL: For the disputed marriage model applicability of each transmission separately. Either accepted report supports disqualification in that case. Do not assume independent underlying authorities.
-/
namespace Talmud.ParallelHalakhaReports
open Catalog

def test (v w z : Person) (h g d : Prop) := v=«rav-huna» ∧ w=«rav-giddel» ∧ z=«rav» ∧ (h → d) ∧ (g → d)

theorem criterion (h g d : Prop) (q : test «rav-huna» «rav-giddel» «rav» h g d) (p : ¬d) :
    ¬h ∧ ¬g ∧ ¬test «rav-huna» «rav-giddel» «rav» (¬h) g d := by
  simp [test,«rav-huna»,«rav-giddel»,«rav»] at * <;> grind

theorem boundary (h g : Prop) :
    (¬test «rav-huna» «rav-giddel» «rav» h False False ∧ ¬test «rav-huna» «rav-giddel» «rav» False g False ↔ h ∧ g) := by
  simp [test,«rav-huna»,«rav-giddel»,«rav»] at * <;> grind

end Talmud.ParallelHalakhaReports
