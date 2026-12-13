import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 1:3:4. Rabbi Tabi reports the Sages’ analogy between communal offerings, challenged because Rabbi Yehuda rejects its premise.
MODEL: Let d mean a communal purification offering dies, c that a communal flour offering is entirely consumed and a acceptance of the proposed transfer from the negative case. Test a one-way analogy. The objection assigns d to Rabbi Yehuda.
-/
namespace Talmud.CommunalOfferingObjection
open Catalog

def test (v w : Person) (d c a : Prop) := v=«rebbi-tebi» ∧ w=«rabbi-yehudah-b-ilai» ∧ ((a ∧ ¬d → ¬c))

theorem criterion (d a : Prop) :
    test «rebbi-tebi» «rabbi-yehudah-b-ilai» d True a ∧ test «rebbi-tebi» «rabbi-yehudah-b-ilai» d False a ↔ d ∨ ¬a := by
  simp [test,«rebbi-tebi»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (d c : Prop) :
    ¬test «rebbi-tebi» «rabbi-yehudah-b-ilai» d c True ↔ ¬d ∧ c := by
  simp [test,«rebbi-tebi»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.CommunalOfferingObjection
