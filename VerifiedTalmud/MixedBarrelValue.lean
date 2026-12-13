import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 49b:7. Ḥisda extends the remedy to a barrel. Four zuz in the concrete case at :8.
MODEL: Value accounting using the English gloss of the forbidden barrel’s value. Retained value is gross value less that amount.
-/
namespace Talmud.MixedBarrelValue
open Catalog

def net (v : Person) (gross forbidden : Nat) :=
  if v=«rav-chisda» then gross-forbidden else 0

theorem fullRemoval (g f : Nat) :
    net «rav-chisda» g f + f = g ↔ f≤g := by
  simp [net]; omega

theorem isolate (g r : Nat) (h : 4≤g) :
    net «rav-chisda» g 4 = r ↔ g=r+4 := by
  simp [net]; omega

theorem gain (g f k : Nat) (h : f≤g) :
    net «rav-chisda» (g+k) f = net «rav-chisda» g f + k := by
  simp [net]; omega

end Talmud.MixedBarrelValue
