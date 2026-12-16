import VerifiedTalmud.Catalog
/-! 2b:17. Rabbi Akiva’s sixth-day reading is the subject of the preceding paragraph. Hold fixed the usual wine libation and count only wine and water. Both allocations initially fit. The allusion to water requires at least one water libation. With two total and wine already required, this determines the allocation. -/
namespace Talmud.TwoLibationsAndTheWaterAllusion
open Catalog

def words : List String := ["ואימא", "תרוייהו", "דחמרא", "סבר", "לה", "כר'", "יהודה", "בן", "בתירה", "דאמר", "רמיזי", "מיא"]

abbrev libations920 (wine water : Nat) := wine + water = 2 ∧ 1 ≤ wine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["סבר", "לה"]) else
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 6).take 3 = ["יהודה", "בן", "בתירה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 0).take 3 = ["ואימא", "תרוייהו", "דחמרא"]) ∧
    (libations920 2 0 ∧ libations920 1 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w a : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 3).take 9 = ["סבר", "לה", "כר'", "יהודה", "בן", "בתירה", "דאמר", "רמיזי", "מיא"]) ∧
    (libations920 w a → 0 < a → w = 1 ∧ a = 1) := by
  refine ⟨by decide, ?_⟩
  unfold libations920
  omega

end Talmud.TwoLibationsAndTheWaterAllusion
