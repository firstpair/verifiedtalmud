import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.MockersTestedByTheTempter
/-! 81b:1. Count the occurrences of Peleimu’s name in the crowd’s repeated words. The aligned story explains that Satan feigned death. The accusation is reported speech. Compare the earlier daily taunt on 81a:15 with the closing appeal for the Merciful One to rebuke Satan. The contrast is between the two utterances in the narrative. -/
namespace Talmud.PeleimuChangesHisFormula
open Catalog

def words : List String := ["תיב", "שפיר", "אמר", "ליה", "הבו", "לי", "כסא", "יהבו", "ליה", "כסא", "אכמר", "שדא", "ביה", "כיחו", "נחרו", "ביה", "שקא", "ומית", "שמעו", "דהוו", "קאמרי", "פלימו", "קטל", "גברא", "פלימו", "קטל", "גברא", "ערק", "וטשא", "נפשיה", "בבית", "הכסא", "אזיל", "בתריה", "נפל", "קמיה", "כי", "דחזייה", "דהוה", "מצטער", "גלי", "ליה", "נפשיה", "אמר", "ליה", "מאי", "טעמא", "אמרת", "הכי", "ואלא", "היכי", "אימא", "אמר", "ליה", "לימא", "מר", "רחמנא", "נגער", "ביה", "בשטן"]

abbrev prior1674 := Talmud.MockersTestedByTheTempter.paragraph15

def inPassage (p : Person) : Bool :=
  if p = «peleimu» then decide ((words.drop 21).take 1 = ["פלימו"]) else
  if p = «satan» then decide ((words.drop 59).take 1 = ["בשטן"]) else
  false

theorem textualCase  :
    (inPassage «peleimu» = true ∧
     inPassage «satan» = true ∧
     (words.drop 21).take 6 = ["פלימו", "קטל", "גברא", "פלימו", "קטל", "גברא"]) ∧
    (words.count "פלימו" = 2 ∧ (words.drop 21).take 3 = (words.drop 24).take 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «peleimu» = true ∧
     inPassage «satan» = true ∧
     (words.drop 54).take 6 = ["לימא", "מר", "רחמנא", "נגער", "ביה", "בשטן"]) ∧
    ((prior1674.drop 6).take 3 = ["גירא","בעיניה","דשטן"] ∧ words.drop (words.length - 4) = ["רחמנא","נגער","ביה","בשטן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeleimuChangesHisFormula
