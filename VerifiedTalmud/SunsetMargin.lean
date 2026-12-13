import VerifiedTalmud.Catalog

namespace Talmud.SunsetMargin
open Catalog

/- SOURCE: Yoma 6a:9–11.
MODELING: Zeira needs sunset after immersion before service. Count the eligible sunsets available in the baseline schedule and whether the night-only alternative costs one. Shimi’s earlier separation is represented by one more available sunset. -/

def ready (p : Person) (available : Nat) (night : Bool) := p=«rav-zera» ∧ (if night then 2 else 1)≤available

theorem tight (n : Nat) : ready «rav-zera» n false ∧ ¬ready «rav-zera» n true ↔ n=1 := by
  simp [ready]; omega

theorem restore (n : Nat) : ready «rav-zera» (n+1) true ↔ ready «rav-zera» n false := by
  simp [ready]

end Talmud.SunsetMargin
