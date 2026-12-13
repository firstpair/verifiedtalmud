import VerifiedTalmud.Catalog
/-! 92a:3–4. DISPUTE Value consumed compared with the wage. Separate a legal limit from advice about future employment. -/
namespace Talmud.LaborerWages
open Catalog

def allowed (p : Option Person) (value wage : Nat) :=
  p ≠ some «rabbi-elazar-hisma» ∨ value ≤ wage

theorem excess (v w : Nat) :
    (allowed none v w ∧ ¬ allowed (some «rabbi-elazar-hisma») v w) ↔ w < v := by
  simp [allowed]

theorem addFruit (v w x : Nat) (h : allowed (some «rabbi-elazar-hisma») v w) :
    allowed (some «rabbi-elazar-hisma») (v+x) w ↔ x ≤ w-v := by
  simp [allowed] at h ⊢; omega

end Talmud.LaborerWages
