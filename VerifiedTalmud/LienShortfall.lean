import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 33b:18-19. Rav Huna son of Rav Yehoshua infers exemption for impairing a lien from the reduced ox valuation.
MODEL: Assume no other source of payment against a claim secured by the animal.
-/
namespace Talmud.LienShortfall
open Catalog

def test (v : Person) (due value : Nat) := if v=«rav-huna-b-r-yehoshua» then min due value else due

theorem shortfall (d v : Nat) :
    d-test «rav-huna-b-r-yehoshua» d v=d-v := by
  simp [test] at * <;> omega

theorem decrease (d v n : Nat) (h : n≤v) :
    test «rav-huna-b-r-yehoshua» d (v-n)<test «rav-huna-b-r-yehoshua» d v ↔ 0<n ∧ v-d<n := by
  simp [test] at * <;> omega

end Talmud.LienShortfall
