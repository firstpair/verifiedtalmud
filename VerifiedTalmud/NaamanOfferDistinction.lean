import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 10:2:25. Elisha declines Naaman’s offer. Gehazi later takes something from him.
MODEL: Use an unspecified positive amount from a common available pool and no receipt by Elisha. Identify no further amount or entitlement.
-/
namespace Talmud.NaamanOfferDistinction
open Catalog

def test (v : Person) (prophet attendant : Person) (available remaining prophetShare attendantShare : Nat) := v=«naaman» ∧ prophet=«elisha» ∧ attendant=«gechazi» ∧ prophetShare=0 ∧ 0<attendantShare ∧ remaining+attendantShare+prophetShare=available

theorem criterion (a r p g : Nat) (_h : test «naaman» «elisha» «gechazi» a r p g) :
    r<a ∧ g=a-r ∧ p<g := by
  simp [test,«naaman»,«elisha»,«gechazi»] at * <;> grind

theorem boundary (a r p g : Nat) (_h : test «naaman» «elisha» «gechazi» a r p g) :
    r+1=a ↔ g=1 := by
  simp [test,«naaman»,«elisha»,«gechazi»] at * <;> grind

end Talmud.NaamanOfferDistinction
