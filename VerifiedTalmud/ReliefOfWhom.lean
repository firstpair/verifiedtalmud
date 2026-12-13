import VerifiedTalmud.Catalog
/-! 11:11:1–2. EXPLANATIONS Do not identify a disagreement about the power to annul with the disagreement about whose distress justifies it. -/
namespace Talmud.ReliefOfWhom
open Catalog

inductive Reason where | noPower | his | hers deriving DecidableEq
def reports (p : Option Person) : Reason :=
  if p = some «rabbi-natan-habavli» then .noPower else if p = none then .his else .hers

theorem distinction : reports (some «rav-zera») = reports (some «rabbi-ila-jerusalem») ∧
    reports (some «rav-zera») ≠ reports none ∧ reports none ≠ reports (some «rabbi-natan-habavli») := by decide

theorem permission : reports (some «rav-zera») ≠ .noPower ∧ reports (some «rabbi-ila-jerusalem») ≠ .noPower ∧
    reports none ≠ .noPower ∧ reports (some «rabbi-natan-habavli») = .noPower := by decide

end Talmud.ReliefOfWhom
