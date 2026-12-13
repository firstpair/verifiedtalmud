import VerifiedTalmud.Catalog
/-! 72b:12–14. TRANSMISSION Two reported readings of the future purification of the two communities in the baraita. The result concerns the reported positions only. -/
namespace Talmud.FutureReading
open Catalog

inductive Group where | first | second deriving DecidableEq
abbrev affirmed (p : Person) (g : Group) :=
  match g with
  | .first | .second => p = «rabbi-yose-b-chalafta»
abbrev report (speaker source : Person) (g : Group) :=
  speaker = «rav-yehudah-b-yechezkel» ∧ source = «shmuel-(amora)» ∧ affirmed «rabbi-yose-b-chalafta» g

theorem recover (p : Person) (g : Group) :
    (affirmed p g ↔ report «rav-yehudah-b-yechezkel» «shmuel-(amora)» g) ↔ p = «rabbi-yose-b-chalafta» := by
  cases g <;> simp [report,affirmed]

theorem exclude (g : Group) : ¬(affirmed «rabbi-meir» g ↔ report «rav-yehudah-b-yechezkel» «shmuel-(amora)» g) := by
  rw [recover]
  decide

end Talmud.FutureReading
