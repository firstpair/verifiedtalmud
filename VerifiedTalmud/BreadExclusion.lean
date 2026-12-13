import VerifiedTalmud.Catalog

namespace Talmud.BreadExclusion
open Catalog

/- SOURCE: Bava Kamma 13b:2–4.
MODELING: Rava excludes the bread from the pool for damages. Use meat value available for collection and a claim already capped under other rules. The bread remains a separate obligation. -/

def recovered (p : Person) (claim meat bread : Nat) := min claim (if p=rava then meat else meat+bread)

theorem short (c m b : Nat) : c-recovered rava c m b=c-m := by
  simp [recovered]; omega

theorem contrast (c m b : Nat) : recovered rava c m b<min c (m+b) ↔ m<c ∧ 0<b := by
  simp [recovered]; omega

end Talmud.BreadExclusion
