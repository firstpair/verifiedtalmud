import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 141a:18. Hold the substance, garment, and Shabbat setting fixed. Only the side from which rubbing is done changes. The aligned explanation compares rubbing from outside to laundering. In this two-sided case reversing the side always reverses permission. -/
namespace Talmud.KahanaOnTheTwoSidesOfTheGarment
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "טיט", "שע\"ג", "בגדו", "מכסכסו", "מבפנים", "ואין", "מכסכסו", "מבחוץ"]

inductive Side1340 where
  | inside | outside
  deriving DecidableEq
open Side1340
abbrev permitted1340 (s : Side1340) := s = inside
abbrev reverse1340 (s : Side1340) := match s with
  | inside => outside
  | outside => inside

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 1).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase  :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 3).take 5 = ["טיט", "שע\"ג", "בגדו", "מכסכסו", "מבפנים"]) ∧
    (permitted1340 inside ∧ reverse1340 outside = inside) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Side1340) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 8).take 3 = ["ואין", "מכסכסו", "מבחוץ"]) ∧
    (permitted1340 (reverse1340 s) ↔ ¬ permitted1340 s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KahanaOnTheTwoSidesOfTheGarment
