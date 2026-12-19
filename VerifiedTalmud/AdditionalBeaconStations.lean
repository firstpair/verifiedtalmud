import VerifiedTalmud.Catalog
/-! 23b:3. Rabbi Shimon ben Elazar adds three named places plus unspecified neighbors. The count omits the neighbors. One report places them between the existing stations. The other assigns the two lists to different sides of the land. -/
namespace Talmud.AdditionalBeaconStations
open Catalog

def words : List String := ["תניא", "ר\"ש", "בן", "אלעזר", "אומר", "אף", "חרים", "וכייר", "וגדר", "וחברותי'", "איכא", "דאמרי", "ביני", "וביני", "הוו", "קיימי", "א\"ד", "להך", "גיסא", "דארץ", "ישראל", "הוו", "קיימי", "מר", "חשיב", "דהאי", "גיסא", "ומר", "חשיב", "דהאי", "גיסא"]

inductive Placement where
  | intermediate | otherSide
  deriving DecidableEq
def interpolates : Placement → Bool
  | .intermediate => true
  | .otherSide => false
def namedStations := ["Harim", "Kayar", "Geder"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 1).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 5).take 4 = ["אף", "חרים", "וכייר", "וגדר"]) ∧
    (namedStations.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Placement) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 10).take 6 = ["איכא", "דאמרי", "ביני", "וביני", "הוו", "קיימי"] ∧
     (words.drop 17).take 6 = ["להך", "גיסא", "דארץ", "ישראל", "הוו", "קיימי"]) ∧
    (interpolates p = true ↔ p = .intermediate) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AdditionalBeaconStations
