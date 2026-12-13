import VerifiedTalmud.Catalog
/-! 109a:9. PROPOSAL Test Rabbi Yohanan’s comparison using only the two cited views. Do not assume that the proposed link to bathing is conclusive. -/
namespace Talmud.GreatSeaReading
open Catalog

inductive Sea where | great | other deriving DecidableEq
abbrev likePool (p : Person) (s : Sea) := p = «rabbi-meir» ∨ (p = «rabbi-yehudah-b-ilai» ∧ s = .great)
abbrev attribution (speaker view : Person) (permit : Bool) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ ((view = «rabbi-meir» ∧ permit = true) ∨ (view = «rabbi-yehudah-b-ilai» ∧ permit = false))

theorem test (p : Person) (b : Bool) (h : attribution «rabbi-yochanan-b-napacha» p b) :
    b = true ↔ (likePool p .great ↔ likePool p .other) := by
  rcases h.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem witness (s : Sea) :
    (likePool «rabbi-meir» s ∧ ¬ likePool «rabbi-yehudah-b-ilai» s) ↔ s = .other := by
  cases s <;> decide

end Talmud.GreatSeaReading
