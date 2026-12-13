import VerifiedTalmud.Catalog
import VerifiedTalmud.RavinaAndAshiOnTheReservationOfProperty
/-! 149b:4. The last twenty-nine words in Abaye’s objection and the report to Rav Ashi at Bava Batra 150a:8 coincide, including Rabbi Shimon’s exception. At the specified alignment the preceding words differ. The reservation rule survives a difference in the ordering of the introduction. -/
namespace Talmud.AbayeReservationParallel
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "וכל", "היכא", "דתני", "קרקע", "קרקע", "דוקא", "והא", "תנן", "הכותב", "כל", "נכסיו", "לעבדו", "יצא", "בן", "חורין", "שייר", "קרקע", "כל", "שהוא", "לא", "יצא", "בן", "חורין", "ר'", "שמעון", "אומר", "לעולם", "הוא", "בן", "חורין", "עד", "שיאמר", "כל", "נכסי", "נתונין", "לפלוני", "עבדי", "חוץ", "מאחד", "מרבוא", "שבהן"]

def counterpart := RavinaAndAshiOnTheReservationOfProperty.words

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 27).take 2 = ["שמעון", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 5 = ["יצא", "בן", "חורין", "שייר", "קרקע"] ∧
     (words.drop 40).take 4 = ["חוץ", "מאחד", "מרבוא", "שבהן"]) ∧
    (words.drop 15 = counterpart.drop 10 ∧ (words.drop 15).length = 29) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 3 = ["כל", "נכסיו", "לעבדו"] ∧
     (words.drop 15).take 3 = ["יצא", "בן", "חורין"]) ∧
    (words[14]? ≠ counterpart[9]? ∧ words[15]? = counterpart[10]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeReservationParallel
