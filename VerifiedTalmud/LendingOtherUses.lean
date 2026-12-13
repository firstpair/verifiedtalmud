import VerifiedTalmud.Catalog
/-! 5:10:2. REPLY Zeira gives a possible alternative use for each implement. The examples establish possibility only. -/
namespace Talmud.LendingOtherUses
open Catalog

inductive Tool where | sieve | screen | mill deriving DecidableEq
inductive Use where | coins | sand | spices deriving DecidableEq
def examples (p : Person) : List (Tool × Use) :=
  if p = «rav-zera» then [(.sieve,.coins),(.screen,.sand),(.mill,.spices)] else []

theorem witness (t : Tool) : ∃ u, (t,u) ∈ examples «rav-zera» := by
  cases t
  · exact ⟨.coins,by decide⟩
  · exact ⟨.sand,by decide⟩
  · exact ⟨.spices,by decide⟩

theorem unique (t s : Tool) (u : Use) (a : (t,u) ∈ examples «rav-zera») (b : (s,u) ∈ examples «rav-zera») :
    t = s := by simp [examples] at *; grind

end Talmud.LendingOtherUses
