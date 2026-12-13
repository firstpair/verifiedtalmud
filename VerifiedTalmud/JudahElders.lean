import VerifiedTalmud.Catalog
/-! 44b:10. INFERENCE Elders and judges each contribute a pair. Choose the least odd panel containing both pairs. -/
namespace Talmud.JudahElders
open Catalog

def required (p : Option Person) := if p = some «rabbi-yehudah-b-ilai» then 2+2 else 2
def sufficient (p : Option Person) (n : Nat) := required p ≤ n ∧ n % 2 = 1

theorem minimal (n : Nat) :
    (sufficient (some «rabbi-yehudah-b-ilai») n ∧ ∀ m, sufficient (some «rabbi-yehudah-b-ilai») m → n ≤ m) ↔ n = 5 := by
  simp [sufficient,required]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩; have := c 5 (by decide) (by decide); omega
  · rintro rfl; refine ⟨by decide,?_⟩; intros; omega

theorem difference (n : Nat) :
    (sufficient none n ∧ ¬sufficient (some «rabbi-yehudah-b-ilai») n) ↔ n = 3 := by
  simp [sufficient,required]; omega

end Talmud.JudahElders
