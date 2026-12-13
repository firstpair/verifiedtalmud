import VerifiedTalmud.Catalog
/-! Jerusalem Berakhot 6:8:2. Count the acts reported for
Rabbi and for Rabbi Akiva at his son’s feast. A count does not identify
the formula or make either custom mandatory. The place example is separate. -/
namespace Talmud.BarrelBlessings
open Catalog

def fig : List String := ["אָכַל", "בְּמִזְרָחָהּ", "שֶׁל", "תְּאֵינָה", "וּבָא", "לֶאֱכוֹל", "בְּמַעֲרָבָהּ", "צָרִיךְ", "לְבָרֵךְ."]

def each (p : Person) (n b : Nat) := (p = «rabi» ∨ p = «rabbi-akiva») ∧ b = n
theorem equalCounts (n a b : Nat) (h : each «rabi» n a) (g : each «rabbi-akiva» n b) : a=b :=
  h.2.trans g.2.symm
theorem combine (n m a b : Nat) (h : each «rabi» n a) (g : each «rabbi-akiva» m b) :
    each «rabbi-akiva» (n+m) (a+b) := ⟨.inr rfl,by rw [h.2,g.2]⟩
theorem once (n : Nat) : each «rabbi-akiva» n 1 ↔ n=1 := by simp [each,eq_comm]
def report (p : Person) (east west : Prop) := (p = «rebbi-thaddeus» ∨ p = «rabbi-simon») ∧ east ∧ west
theorem place (e w : Prop) : report «rebbi-thaddeus» e w ↔ report «rabbi-simon» e w := by simp [report]

end Talmud.BarrelBlessings
