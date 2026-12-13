import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:4:8. Yehuda resists extending redemption from impure second tithe to an impure purchase with tithe money by distinguishing prior redeemability.
MODEL: Compare a bare analogy with one requiring the clean distant redemption precedent. Test only this argument.
-/
namespace Talmud.PurchasedTitheDistinction
open Catalog

def test (v : Person) (strict impure cleanPrecedent : Prop) := v=«rabbi-yehudah-b-ilai» ∧ impure ∧ (strict → cleanPrecedent)

theorem criterion (i c : Prop) :
    test «rabbi-yehudah-b-ilai» False i c ∧ ¬test «rabbi-yehudah-b-ilai» True i c ↔ i ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (i c : Prop) :
    (test «rabbi-yehudah-b-ilai» False i c ↔ test «rabbi-yehudah-b-ilai» True i c) ↔ (i → c) := by
  simp [test] at * <;> grind

end Talmud.PurchasedTitheDistinction
