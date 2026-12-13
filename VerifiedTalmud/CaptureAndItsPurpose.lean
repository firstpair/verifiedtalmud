import VerifiedTalmud.Catalog
/-! 107b:10. In Rav Yehuda’s report from Rav, the same completed capture receives opposite liability judgments when the purpose changes from protection to use of the animal. In this two-case model of Rabbi Shimon’s rule, exemption on a completed capture excludes the purpose requiring the animal itself. The conclusion needs the completion premise. -/
namespace Talmud.CaptureAndItsPurpose
open Catalog

def words : List String := ["ואיכא", "דמתני", "לה", "אהא", "הצד", "נחש", "בשבת", "אם", "מתעסק", "בו", "שלא", "ישכנו", "פטור", "אם", "לרפואה", "חייב", "מאן", "תנא", "אמר", "רב", "יהודה", "אמר", "רב", "רבי", "שמעון", "היא", "דאמר", "מלאכה", "שאינה", "צריכה", "לגופה", "פטור", "עליה"]

def liable (captured needsAnimal : Bool) := captured && needsAnimal

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 19).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 21).take 3 = ["אמר", "רב", "רבי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 9 = ["אם", "מתעסק", "בו", "שלא", "ישכנו", "פטור", "אם", "לרפואה", "חייב"]) ∧
    (liable c false ≠ liable c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 10 = ["רבי", "שמעון", "היא", "דאמר", "מלאכה", "שאינה", "צריכה", "לגופה", "פטור", "עליה"]) ∧
    ((liable c n = false ∧ n = true) ↔ c = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases n <;> decide

end Talmud.CaptureAndItsPurpose
