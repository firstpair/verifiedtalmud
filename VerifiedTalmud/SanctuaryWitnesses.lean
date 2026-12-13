import VerifiedTalmud.Catalog
/-! 2:2:2. EXEGESIS Rav associates successive phrases with institutions. These are textual cues, not an assignment of offices to every individual. -/
namespace Talmud.SanctuaryWitnesses
open Catalog

inductive Cue where | king | prophet | oracle | court deriving DecidableEq
def proofText (p : Person) (c : Cue) : Person :=
  if p = «rav» then
    match c with
    | .king | .court => «king-david»
    | .prophet => «gad-the-seer»
    | .oracle => «king-solomon»
  else p

theorem david (c : Cue) : proofText «rav» c = «king-david» ↔ c = .king ∨ c = .court := by
  cases c <;> decide

theorem distinct (c : Cue) :
    (proofText «rav» c = «gad-the-seer» ↔ c = .prophet) ∧ (proofText «rav» c = «king-solomon» ↔ c = .oracle) := by
  cases c <;> decide

theorem collision (a b : Cue) (h : a ≠ b) (k : proofText «rav» a = proofText «rav» b) :
    proofText «rav» a = «king-david» := by
  cases a <;> cases b <;> revert h k <;> decide

end Talmud.SanctuaryWitnesses
