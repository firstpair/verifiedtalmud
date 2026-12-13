import VerifiedTalmud.Catalog

namespace Talmud.FourCubitCalibration
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 1:2:4.
MODELING: Formalize Hisda's adopted four-cubit recognition test with maximum ranges at one moment. Assume familiar recognized beyond four and stranger short of four. Occasional visitor is intermediate. -/

def contrast (p : Person) (familiar : Nat) (visitor : Nat) (stranger : Nat) := p=«rav-chisda» ∧ stranger<4 ∧ 4<familiar ∧ stranger≤visitor ∧ visitor≤familiar

theorem mixedClassifications (familiar : Nat) (visitor : Nat) (stranger : Nat) : contrast «rav-chisda» familiar visitor stranger → 4≤familiar ∧ ¬4≤stranger := by
  unfold contrast at *
  grind

theorem whichSubjectMatters (familiar : Nat) (visitor : Nat) (stranger : Nat) : contrast «rav-chisda» familiar visitor stranger → contrast «rav-chisda» familiar 3 stranger ∧ contrast «rav-chisda» familiar 4 stranger := by
  unfold contrast at *
  grind

end Talmud.FourCubitCalibration
