import VerifiedTalmud.Catalog
/-! 19a:1–5. TRANSMISSION Compare the reports with the qualifying posts either present or absent. Ignore the separate case of the wall visible only from the inside. -/
namespace Talmud.PorticoReports
open Catalog

inductive Version where | sura | pumbedita deriving DecidableEq

abbrev fit (v : Version) (p : Person) (posts : Bool) :=
  match v with
  | .sura => posts = true ∨ p = «abaye»
  | .pumbedita => posts = true ∧ p = «abaye»

theorem pointOfDispute (v : Version) (b : Bool) :
    (fit v «abaye» b ∧ ¬fit v «rava» b) ↔ (v = .sura ↔ b = false) := by
  cases v <;> cases b <;> decide

theorem crossed (b : Bool) : fit .sura «rava» b ↔ fit .pumbedita «abaye» b := by
  cases b <;> decide

theorem recover (v : Version) (p : Person) (hp : p = «abaye» ∨ p = «rava») :
    (∀ b, fit v p b) ↔ v = .sura ∧ p = «abaye» := by
  rcases hp with rfl|rfl <;> cases v <;> decide

end Talmud.PorticoReports
