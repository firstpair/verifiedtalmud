import VerifiedTalmud.Catalog

namespace Talmud.TimelyPartialAdmission
open Catalog

/- SOURCE: Shevuot 46a:8–9.
MODELING: Formalize Rabbi Yehuda's two wage cases as positive partial admissions of a balance. Test the special oath route only. Treat the gold dinar as twenty-five silver in the stated example. -/

def oath (p : Person) (claimed : Nat) (admitted : Nat) (timely : Prop) := p=«rabbi-yehudah-b-ilai» ∧ timely ∧ 0<admitted ∧ admitted<claimed

theorem sharedProportion (timely : Prop) : (oath «rabbi-yehudah-b-ilai» 50 25 timely ∧ oath «rabbi-yehudah-b-ilai» 2 1 timely) ↔ timely := by
  unfold oath at *
  grind

theorem boundaryOfPartialAdmission (claimed : Nat) (admitted : Nat) (timely : Prop) : oath «rabbi-yehudah-b-ilai» claimed admitted timely → (¬oath «rabbi-yehudah-b-ilai» claimed (admitted+1) timely ↔ claimed-admitted=1) := by
  unfold oath at *
  grind

end Talmud.TimelyPartialAdmission
