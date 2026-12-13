import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 4:4:6. Hisda distinguishes the last offering. Zeira sends the individual surplus to donation even with a peace offering last.
MODEL: Count funds from two independent accounts of the specified kinds.
-/
namespace Talmud.SurplusOrder
open Catalog

def donated (v : Person) (purification peace : Nat) :=
  purification + if v=«rav-zera» then peace else 0

theorem difference (a b : Nat) :
    donated «rav-zera» a b - donated «rav-chisda» a b = b := by
  simp [donated,«rav-zera»,«rav-chisda»]

theorem inversion (a b x y : Nat) :
    (donated «rav-zera» a b=x ∧ donated «rav-chisda» a b=y) ↔
      y≤x ∧ a=y ∧ b=x-y := by
  simp [donated,«rav-zera»,«rav-chisda»]; omega

theorem redistribution (a b k : Nat) (h : k≤b) :
    donated «rav-zera» (a+k) (b-k) = donated «rav-zera» a b ∧
    donated «rav-chisda» (a+k) (b-k)=donated «rav-chisda» a b+k := by
  simp [donated,«rav-zera»,«rav-chisda»]; omega

end Talmud.SurplusOrder
