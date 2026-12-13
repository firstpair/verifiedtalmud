import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:5:2. Rebbi allows partial manumission by a single owner. The alternative requires only one partner to free his own share.
MODEL: An even total of title units. The second route preserves the other partner’s entire interest. This models origins of the mixed status, independently of the remedy.
-/
namespace Talmud.HalfStatusRoutes
open Catalog

def reachable (v : Option Person) (half freed : Nat) (joint : Prop) :=
  freed=half ∧ (joint ∨ v=some «rabi»)

theorem infer (n f : Nat) (j : Prop) :
    reachable (some «rabi») n f j ∧ ¬reachable none n f j ↔ f=n ∧ ¬j := by
  simp [reachable] <;> grind

theorem equalPartners (n a b : Nat) (h : a+b=2*n) :
    reachable (some «rabi») n a True ↔ a=b := by
  simp [reachable]; omega

end Talmud.HalfStatusRoutes
