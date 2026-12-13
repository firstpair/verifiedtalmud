import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 52b:5-8. Rav Naḥman bar Yitzḥak cites two handfuls of frankincense and three log of oil during a vacancy. The Gemara identifies Abba Yose ben Dostai’s baseline.
MODEL: Assume both ingredients scale by the same whole factor and oil ordinarily totals three log. Test that assumption against the cited pair.
-/
namespace Talmud.GriddleProvision
open Catalog

def daily (v : Person) (incense oil : Nat) :=
  v=«abba-yose-b-dostai» ∧ incense=2 ∧ oil=3
def vacancy (v : Person) (incense oil : Nat) :=
  v=«rav-nahman-b-yitzhak» ∧ incense=1+1 ∧ 2*oil=3+3

theorem forcedBaseline (i k : Nat) :
    vacancy «rav-nahman-b-yitzhak» (i*k) (3*k) ↔ k=1 ∧ daily «abba-yose-b-dostai» i 3 := by
  simp [vacancy,daily]; constructor
  · intro h; have e : k=1 := by omega
    subst k; omega
  · rintro ⟨rfl,rfl⟩; decide

theorem independent (k l : Nat) :
    vacancy «rav-nahman-b-yitzhak» (1*k) (3*l) ↔ k=2 ∧ l=1 := by
  simp [vacancy]; omega

end Talmud.GriddleProvision
