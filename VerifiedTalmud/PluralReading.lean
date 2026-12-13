import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 91a:15. Ukva bar Hinana of Perishna challenges Rava. Rava reads the independent group as plural, then distinguishes combinations at 91a:16.
MODEL: First Passover only. Compare the objection's singular reading with Rava's plural for an all-women group. In the second test count only the three named categories.
-/
namespace Talmud.PluralReading
open Catalog

def independent (reading : Person) (n : Nat) :=
  if reading = «rav-ukva-b-hinana-from-perishna» then n = 1 else 2 ≤ n

def sizeRule (v : Person) (n : Nat) := v = «rabbi-yehudah-b-ilai» ∧ 2 ≤ n

def composition (v : Person) (w s m : Nat) :=
  v = «rava» ∧ ¬ (0 < w ∧ 0 < s) ∧ ¬ (0 < m ∧ 0 < s)

theorem singular (n : Nat) (h : independent «rav-ukva-b-hinana-from-perishna» n) :
    ¬ sizeRule «rabbi-yehudah-b-ilai» n := by
  simp [independent, sizeRule] at *
  omega

theorem plural (n : Nat) :
    independent «rava» n ↔ sizeRule «rabbi-yehudah-b-ilai» n ∧ composition «rava» n 0 0 := by
  simp [independent, sizeRule, composition, «rava», «rav-ukva-b-hinana-from-perishna»]

theorem mixed (w s m : Nat) (h : 0 < w + m) :
    composition «rava» w s m ↔ s = 0 := by
  simp [composition]
  omega

end Talmud.PluralReading
