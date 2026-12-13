import VerifiedTalmud.Catalog
/-! 16a:6. DISPUTE Distinguish judgment from sealing. The second differs by subject in Judah’s report. -/
namespace Talmud.FourSeals
open Catalog

inductive Subject where | grain | fruit | water | people deriving DecidableEq
inductive Time where | atonement | passover | weeks | booths deriving DecidableEq
def sealDate (p : Person) (s : Subject) : Time :=
  if p = «rabbi-meir» then .atonement else match s with
  | .grain => .passover | .fruit => .weeks | .water => .booths | .people => .atonement

theorem common (s : Subject) : sealDate «rabbi-meir» s = sealDate «rabbi-yehudah-b-ilai» s ↔ s = .people := by
  cases s <;> decide

theorem recover (s t : Subject) :
    sealDate «rabbi-meir» s = sealDate «rabbi-meir» t ∧ (sealDate «rabbi-yehudah-b-ilai» s = sealDate «rabbi-yehudah-b-ilai» t ↔ s = t) := by
  cases s <;> cases t <;> decide

theorem complete (d : Time) : ∃ s, sealDate «rabbi-yehudah-b-ilai» s = d := by
  cases d
  · exact ⟨.people,by decide⟩
  · exact ⟨.grain,by decide⟩
  · exact ⟨.fruit,by decide⟩
  · exact ⟨.water,by decide⟩

end Talmud.FourSeals
