import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 39b:17. Rabbi Yehuda retains the initial half and provides for collection from the animal. Rabbi Yaakov declines that appointment.
MODEL: Assume equal halves and full recovery of the later half. Cap recovery of the earlier half at the available value.
-/
namespace Talmud.StewardCollection
open Catalog

def test (v : Person) (half value : Nat) := if v=«rabbi-yehudah-b-ilai» then half+min half value else half

theorem shortfall (h a : Nat) :
    2*h-test «rabbi-yehudah-b-ilai» h a=h-a := by
  simp [test] at * <;> omega

theorem increase (h a b : Nat) (k : a<b) :
    test «rabbi-yehudah-b-ilai» h a<test «rabbi-yehudah-b-ilai» h b ↔ a<h := by
  simp [test] at * <;> omega

end Talmud.StewardCollection
