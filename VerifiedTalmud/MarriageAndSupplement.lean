import VerifiedTalmud.Catalog
/-! 47a:11. AMOUNTS Compare the two bases and an arbitrary supplement on Elazar ben Azarya’s reading. -/
namespace Talmud.MarriageAndSupplement
open Catalog

def payment (p : Person) (married widow : Bool) (extra : Nat) :=
  (if widow then 100 else 200) + if p = «rabbi-elazar-b-azaryah» ∧ married = false then 0 else extra

theorem offset (x : Nat) :
    payment «rabbi-elazar-b-azaryah» true true x = payment «rabbi-elazar-b-azaryah» false false x ↔ x = 100 := by
  simp [payment]; omega

theorem visible (w : Bool) (x y : Nat) :
    (payment «rabbi-elazar-b-azaryah» false w x = payment «rabbi-elazar-b-azaryah» false w y ∧
     payment «rabbi-elazar-b-azaryah» true w x ≠ payment «rabbi-elazar-b-azaryah» true w y) ↔ x ≠ y := by
  cases w <;> simp [payment]

end Talmud.MarriageAndSupplement
