import VerifiedTalmud.Catalog
/-! 66b:15–17. RECONCILIATION In the reply, three kinship expressions refer to relatives through a female link. Encode the paths from the Levite. -/
namespace Talmud.LeviticalKin
open Catalog

inductive Link where | father | mother | son | daughter deriving DecidableEq
inductive Kin where | elder | brother | young deriving DecidableEq
def route (speaker : Person) (k : Kin) :=
  if speaker = «rav-yehudah-b-yechezkel» then
    match k with
    | .elder => [Link.mother, .father]
    | .brother => [.mother,.son]
    | .young => [.daughter,.son]
  else []

theorem first (k : Kin) : (route «rav-yehudah-b-yechezkel» k).head? = some .mother ↔ k ≠ .young := by
  cases k <;> decide

theorem distinct (x y : Kin) : route «rav-yehudah-b-yechezkel» x = route «rav-yehudah-b-yechezkel» y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem female (k : Kin) :
    Link.mother ∈ route «rav-yehudah-b-yechezkel» k ∨ Link.daughter ∈ route «rav-yehudah-b-yechezkel» k := by cases k <;> decide

end Talmud.LeviticalKin
