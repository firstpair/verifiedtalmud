import VerifiedTalmud.Catalog

namespace Talmud.FoxReports
open Catalog
set_option autoImplicit false

def report (p : Person) (f r j : Prop) := p=«rav-safra» ∧ ((r ↔ ¬f) ∧ (j → (r ↔ f)))

theorem correction (f r j : Prop) (x : report «rav-safra» f r j) : ¬j ∧ ¬report «rav-safra» f r True := by
  unfold report at *
  grind

theorem undecided (j : Prop) : (report «rav-safra» True False j ∧ report «rav-safra» False True j) ↔ ¬j := by
  unfold report at *
  grind

end Talmud.FoxReports
