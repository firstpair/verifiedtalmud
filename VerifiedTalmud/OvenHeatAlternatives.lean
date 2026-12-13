import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:1:10. Rabbi Yose son of Rabbi Abun allows faster roasting without a separate contribution by the oven beyond retaining heat.
MODEL: Scale the reported half-hour and hour by a positive integral time unit h for the half-hour. The earlier conclusion of roasting is compared at a shared observation time without imposing a thermal model.
-/
namespace Talmud.OvenHeatAlternatives
open Catalog

def test (v : Person) (h t : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (0<h ∧ h≤t ∧ t<2*h)

theorem criterion (h t : Nat) :
    test «rebbi-yose-b-rebbu-abun» h t ↔ 0<h ∧ h≤t ∧ t-h<h := by
  simp [test] at * <;> grind

theorem boundary (h t d : Nat) (q : test «rebbi-yose-b-rebbu-abun» h t) :
    ¬test «rebbi-yose-b-rebbu-abun» h (t+d) ↔ 2*h-t≤d := by
  simp [test] at * <;> grind

end Talmud.OvenHeatAlternatives
