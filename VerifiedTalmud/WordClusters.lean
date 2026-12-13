import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 115b:6. Rav Ḥisda reads Rav Huna as allowing scattered intact words.
MODEL: Count letters in whole words separately from isolated letters, in a worn scroll subject to this test.
-/
namespace Talmud.WordClusters
open Catalog

def rescue (v : Person) (whole loose : Nat) :=
  85 ≤ whole + (if v=«rav-chisda» then loose else 0)

theorem shortfall (w l : Nat) :
    (rescue «rav-chisda» w l ∧ ¬rescue «rav-huna» w l) ↔ 0<85-w ∧ 85-w≤l := by
  simp [rescue,«rav-chisda»,«rav-huna»]; omega

theorem fragility (w l k : Nat) (h : k≤w) (ha : rescue «rav-huna» w l) :
    rescue «rav-chisda» (w-k) (l+k) ∧ (rescue «rav-huna» (w-k) (l+k) ↔ k≤w-85) := by
  simp [rescue,«rav-chisda»,«rav-huna»] at *; omega

end Talmud.WordClusters
