import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 54a:3-5. Shmuel contrasts clearing both sizes of wood with taking only large pieces, and a single water opening with an inlet and outlet.
MODEL: Compare the indicated intent across separate acts. Count tree size classes removed and water openings only for the patterns described.
-/
namespace Talmud.IntentIndicators
open Catalog

def indication (v : Person) (wood : Bool) (number : Nat) :=
  v=«shmuel-(amora)» ∧ number=if wood then 2 else 1

theorem sameCount (n : Nat) (h : 1≤n) (k : n≤2) :
    indication «shmuel-(amora)» true n ↔ ¬indication «shmuel-(amora)» false n := by
  simp [indication]; omega

theorem complement (n m : Nat) (h : 1≤n) (k : n≤2) (a : 1≤m) (b : m≤2) :
    (indication «shmuel-(amora)» true n ↔ indication «shmuel-(amora)» false m) ↔ n+m=3 := by
  simp [indication]; omega

end Talmud.IntentIndicators
