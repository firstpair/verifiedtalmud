import VerifiedTalmud.Catalog

namespace Talmud.PraiseDisclosure
open Catalog
set_option autoImplicit false

def risk (p : Person) (b n r : Prop) := p=«rav-dimi-brother-of-rav-safra» ∧ (n ∧ (b ∨ r))

theorem extension (b n r : Prop) : (risk «rav-dimi-brother-of-rav-safra» b n r ∧ ¬ risk «rav-dimi-brother-of-rav-safra» b n False) ↔ n ∧ ¬b ∧ r := by
  unfold risk at *
  grind

theorem contrast (n r : Prop) : (risk «rav-dimi-brother-of-rav-safra» True n r ∧ risk «rav-dimi-brother-of-rav-safra» False n r) ↔ n ∧ r := by
  unfold risk at *
  grind

end Talmud.PraiseDisclosure
