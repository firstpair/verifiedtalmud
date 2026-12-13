import VerifiedTalmud.Catalog

namespace Talmud.LightAnalogy
open Catalog

/- SOURCE: Sanhedrin 39a:11.
MODELING: Gamliel’s sunlight analogy tests whether multiple qualifying assemblies require distinct sources. Use two disjoint assemblies with a single shared source, without theological conclusions. -/

def lightAnalogy (p : Person) (a : Nat) (b : Nat) := p=«rabban-gamliel» ∧ (10≤a ∧ 10≤b)

theorem criterion (a : Nat) (b : Nat) (h : lightAnalogy «rabban-gamliel» a b) : 20≤a+b ∧ (a+b=20 → a=10 ∧ b=10) := by
  unfold lightAnalogy at *
  grind

theorem consequence (a : Nat) (b : Nat) (h : lightAnalogy «rabban-gamliel» a b) (n : Nat) : lightAnalogy «rabban-gamliel» (a-n) (b+n) ↔ n≤a-10 := by
  unfold lightAnalogy at *
  grind

end Talmud.LightAnalogy
