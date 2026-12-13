import VerifiedTalmud.Catalog

namespace Talmud.GeneralNeed
open Catalog

/- SOURCE: Ketubot 7a:6–7.
MODELING: Ashi’s distinction between access and common need. Compare the tests only for the issue raised in this exchange. -/

def test (p : Person) (needed : Prop) := p=«rav-ashi» ∧ needed

theorem rareFood (available : Prop) (needed : Prop) : test «rav-ashi» needed → ¬available → ¬(needed → available) := by
  unfold test at *
  grind

theorem availableLuxury (available : Prop) (needed : Prop) : available → ¬test «rav-ashi» needed → ¬(available → needed) := by
  unfold test at *
  grind

end Talmud.GeneralNeed
