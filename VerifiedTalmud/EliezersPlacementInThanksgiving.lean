import VerifiedTalmud.Catalog
/-! 33b:2. The quoted heading gives his placement in Thanksgiving. Its status as a practical ruling is considered separately below. Thanksgiving occupies position seventeen in the eighteen-blessing count used by the translation. If the number preceding it changes, the same named blessing changes ordinal position. -/
namespace Talmud.EliezersPlacementInThanksgiving
open Catalog

def words : List String := ["ר'", "אליעזר", "אומר", "בהודאה:"]

abbrev position140 (before : Nat) := before + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 4 = ["ר'", "אליעזר", "אומר", "בהודאה:"]) ∧
    (words.drop 2 = ["אומר","בהודאה:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 2 = ["אומר", "בהודאה:"]) ∧
    (position140 16 = 17 ∧ (position140 n = 17 ↔ n = 16)) := by
  refine ⟨by decide, ?_⟩
  unfold position140; omega

end Talmud.EliezersPlacementInThanksgiving
