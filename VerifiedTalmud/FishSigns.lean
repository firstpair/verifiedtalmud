import VerifiedTalmud.Catalog
/-! 59a:7. DISTINCTION Isolate differences in the lists of signs for fish and locusts. -/
namespace Talmud.FishSigns
open Catalog

def fish (p : Option Person) (f s : Nat) := 1 ≤ f ∧ (if p = some «rabbi-yehudah-b-ilai» then 2 else 1) ≤ s

theorem singleScale (f s : Nat) :
    (fish none f s ∧ ¬ fish (some «rabbi-yehudah-b-ilai») f s) ↔ 0 < f ∧ s = 1 := by
  simp [fish]; omega

def locust (p : Option Person) (features named : Prop) := features ∧ (p = some «rabbi-yose-b-chalafta» → named)

theorem designation (f n : Prop) :
    (locust none f n ∧ ¬locust (some «rabbi-yose-b-chalafta») f n) ↔ f ∧ ¬n := by
  simp [locust]; grind

end Talmud.FishSigns
