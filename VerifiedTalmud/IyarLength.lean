import VerifiedTalmud.Catalog

namespace Talmud.IyarLength
open Catalog

/- SOURCE: Shabbat 87b:5.
MODELING: Rav Pappa takes the fifteenth of Iyar as Sabbath. Count Sunday zero through Sabbath six. Consider the two proposed month lengths only. -/

def sivan (p : Person) (length weekday : Nat) :=
 p=«rav-pappa» ∧ (length=29 ∨ length=30) ∧ weekday=(6+length+1-15)%7

theorem sunday (n : Nat) : sivan «rav-pappa» n 0 ↔ n=29 := by
  simp [sivan]; omega

theorem monday (n : Nat) : sivan «rav-pappa» n 1 ↔ n=30 := by
  simp [sivan]; omega

end Talmud.IyarLength
