import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 4:12:4. Rabbi Hila transmits Rabbi Yannai’s equivalence of buyer and seller for wine kept on the specified property.
MODEL: Hold the stated premises fixed for either owner. Analyze a resident’s presence together with possession of both key and seal. The conditions are common across transaction roles.
-/
namespace Talmud.BuyerSellerWine
open Catalog

def test (v w : Person) (r k s : Prop) := v=«rabbi-ila-jerusalem» ∧ w=«rabbi-yannai» ∧ (r ∧ k ∧ s)

theorem criterion (r k s : Prop) :
    (¬test «rabbi-ila-jerusalem» «rabbi-yannai» r k s ∧ test «rabbi-ila-jerusalem» «rabbi-yannai» True k s) ↔ ¬r ∧ k ∧ s := by
  simp [test,«rabbi-ila-jerusalem»,«rabbi-yannai»] at * <;> grind

theorem boundary (r k s : Prop) (h : test «rabbi-ila-jerusalem» «rabbi-yannai» r k s) :
    k ∧ s ∧ r ∧ ¬test «rabbi-ila-jerusalem» «rabbi-yannai» False k s ∧ ¬test «rabbi-ila-jerusalem» «rabbi-yannai» r False s ∧ ¬test «rabbi-ila-jerusalem» «rabbi-yannai» r k False := by
  simp [test,«rabbi-ila-jerusalem»,«rabbi-yannai»] at * <;> grind

end Talmud.BuyerSellerWine
