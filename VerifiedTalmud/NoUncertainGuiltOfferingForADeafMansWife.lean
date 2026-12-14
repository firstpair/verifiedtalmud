import VerifiedTalmud.Catalog
/-! 113a:11. The first flag records a doubtfully married woman; the second that her husband is a deaf-mute. Shmuel holds that such a marriage does not even count as doubtful. When the woman’s marriage is doubtful and her husband is not a deaf-mute. -/
namespace Talmud.NoUncertainGuiltOfferingForADeafMansWife
open Catalog

def words : List String := ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "שמואל", "אשת", "חרש", "אין", "חייבין", "עליה", "אשם", "תלוי"]

abbrev ashamTaluy (doubtfulMarriage deafHusband : Bool) := doubtfulMarriage && !deafHusband

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 0).take 5 = ["אמר", "רב", "חייא", "בר", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 7 = ["אשת", "חרש", "אין", "חייבין", "עליה", "אשם", "תלוי"]) ∧
    (ashamTaluy d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 2 = ["אשם", "תלוי"]) ∧
    (ashamTaluy true false = true ∧ ashamTaluy false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoUncertainGuiltOfferingForADeafMansWife
