import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 104b:2-5. Rav Ashi leaves the timing of classification unresolved when a field becomes a garden or conversely.
MODEL: Compare the nine-qab field and half-qab garden thresholds alone, assuming any separate tolerance adjustment is complete. Count in quarter-qab units.
-/
namespace Talmud.GardenConversion
open Catalog

def meets (asker : Person) (garden : Bool) (n : Nat) :=
  asker=«rav-ashi» ∧ (if garden then 2 else 36)≤n

theorem interval (n : Nat) :
    ¬(meets «rav-ashi» true n ↔ meets «rav-ashi» false n) ↔ 2≤n ∧ n<36 := by
  simp [meets]; omega

theorem robust (n d : Nat) :
    (∀ x, n≤x → x≤n+d → meets «rav-ashi» true x ∧ ¬meets «rav-ashi» false x) ↔ 2≤n ∧ n+d<36 := by
  simp [meets]; constructor
  · intro k; have a:=k n (by omega) (by omega); have b:=k (n+d) (by omega) (by omega); omega
  · intros; omega

end Talmud.GardenConversion
