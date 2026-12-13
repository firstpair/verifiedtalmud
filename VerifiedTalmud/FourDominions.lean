import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 53b:11. Two versions of the answer to Abraham following :10.
MODEL: Natural duration units. The first version compares four copies of the entire total to one. The second models simultaneous beginnings with unchanged individual lengths.
-/
namespace Talmud.FourDominions
open Catalog

def aggregate (p : Person) (a b c d : Nat) :=
  if p=«abraham» then a+b+c+d else 0

def parallelTime (p : Person) (a b c d : Nat) :=
  if p=«abraham» then max (max a b) (max c d) else 0

theorem firstVersion (a b c d : Nat) :
    4*(a+b+c+d)-aggregate «abraham» a b c d = 3*(a+b+c+d) := by
  simp [aggregate]; omega

theorem secondVersion (a b c d : Nat) :
    parallelTime «abraham» a b c d ≤ aggregate «abraham» a b c d ∧
    aggregate «abraham» a b c d ≤ 4*parallelTime «abraham» a b c d := by
  simp [parallelTime,aggregate]; omega

theorem strictReduction (a b c d : Nat) (x : 0<a) (y : 0<b) :
    parallelTime «abraham» a b c d < aggregate «abraham» a b c d := by
  simp [parallelTime,aggregate]; omega

end Talmud.FourDominions
