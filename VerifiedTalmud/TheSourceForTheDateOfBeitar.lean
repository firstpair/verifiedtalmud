import VerifiedTalmud.Catalog
/-! 29a:13. The aligned edition reads gemara here as a received tradition for the Ninth of Av. The three possible bases describe the evidence offered on this line. Separate the source of the date from the date itself. This classification concerns only the brief answer about Beitar. -/
namespace Talmud.TheSourceForTheDateOfBeitar
open Catalog

def words : List String := ["נלכדה", "ביתר", "גמרא"]

inductive Basis1749 where | tradition | calculation | verse deriving DecidableEq
abbrev source1749 (b : Basis1749) := decide (b = .tradition)

theorem textualCase (b : Basis1749) :
    ((words.drop 0).take 3 = ["נלכדה", "ביתר", "גמרא"]) ∧
    (source1749 b = true ↔ b = .tradition) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 0).take 3 = ["נלכדה", "ביתר", "גמרא"]) ∧
    (source1749 .calculation = false ∧ source1749 .verse = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSourceForTheDateOfBeitar
