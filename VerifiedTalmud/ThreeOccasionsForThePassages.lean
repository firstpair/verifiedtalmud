import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17a:1. Rav Adda of Jaffa introduces Rabbi Yehuda’s rationale on 16b. The whole list belongs to that explanation of the Remembrances and Shofarot passages. The Jubilee reference means its Day of Atonement. The third listed occasion is distinct from each calendar entry. Ordinary public fasting by itself supplies none of the three. -/
namespace Talmud.ThreeOccasionsForThePassages
open Catalog

def words : List String := ["אלא", "בראש", "השנה", "וביובלות", "ובשעת", "מלחמה:"]

inductive Occasion928 where | newYear | jubileeAtonement | war | ordinaryFast deriving DecidableEq
open Occasion928
abbrev listed928 (d : Occasion928) := d ∈ [newYear, jubileeAtonement, war]

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-of-yafo» then decide ((words.drop 0).take 3 = ["אלא", "בראש", "השנה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["וביובלות"]) else
  false

theorem textualCase (d : Occasion928) :
    (inPassage «rav-adda-of-yafo» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אלא", "בראש", "השנה", "וביובלות", "ובשעת", "מלחמה:"]) ∧
    (listed928 d ↔ d ≠ ordinaryFast) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-adda-of-yafo» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אלא", "בראש", "השנה", "וביובלות", "ובשעת", "מלחמה:"]) ∧
    (listed928 war ∧ war ≠ newYear ∧ war ≠ jubileeAtonement ∧ ¬ listed928 ordinaryFast) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeOccasionsForThePassages
