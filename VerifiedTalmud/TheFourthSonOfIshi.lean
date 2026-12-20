import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.SevenNamesAndTwoJozabads
/-! 54a:5. Compare the captains at the head of the five hundred men. The first three names agree. In the fourth position Yoma has an extra vav after ayin. Preserve both spellings in the quotations. Yoma asks about the duration implied by the wording. Bava Batra asks about descent. Compare the six closing words of the same episode without transferring either conclusion to the other argument. -/
namespace Talmud.TheFourthSonOfIshi
open Catalog

def words : List String := ["אמר", "ליה", "הכא", "כתיב", "שם", "התם", "לא", "כתיב", "שם", "וכל", "היכא", "דכתיב", "שם", "לעולם", "הוא", "מיתיבי", "(דברי", "הימים", "א", "ד,", "מב)", "ומהם", "מן", "בני", "שמעון", "הלכו", "להר", "שעיר", "אנשים", "חמש", "מאות", "ופלטיה", "ונעריה", "ורפיה", "ועוזיאל", "בני", "ישעי", "בראשם", "ויכו", "את", "שארית", "הפליטה", "לעמלק", "וישבו", "שם", "עד", "היום", "הזה"]


def captains := (words.drop 31).take 4
def endOfQuote := words.drop 42
def comparison := SevenNamesAndTwoJozabads.four

def inPassage (p : Person) : Bool :=
  if p = «ishi-of-simeon» then decide ((words.drop 35).take 2 = ["בני", "ישעי"]) else
  if p = «pelatiah-son-of-ishi» then decide ((words.drop 31).take 1 = ["ופלטיה"]) else
  if p = «neariah-son-of-ishi» then decide ((words.drop 32).take 1 = ["ונעריה"]) else
  if p = «rephaiah-son-of-ishi» then decide ((words.drop 33).take 1 = ["ורפיה"]) else
  if p = «uzziel» then decide ((words.drop 34).take 1 = ["ועוזיאל"]) else
  false

theorem oneAdditionalLetter :
    (inPassage «pelatiah-son-of-ishi» = true ∧
     inPassage «neariah-son-of-ishi» = true ∧
     inPassage «rephaiah-son-of-ishi» = true ∧
     inPassage «uzziel» = true ∧
     inPassage «ishi-of-simeon» = true ∧
     (words.drop 31).take 7 = ["ופלטיה", "ונעריה", "ורפיה", "ועוזיאל", "בני", "ישעי", "בראשם"]) ∧
    (captains.take 3 = comparison.take 3 ∧ captains.drop 3 = ["ועוזיאל"] ∧ comparison.drop 3 = ["ועזיאל"] ∧ captains.length = comparison.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sameEnding :
    (inPassage «ishi-of-simeon» = true ∧
     (words.drop 35).take 3 = ["בני", "ישעי", "בראשם"] ∧
     (words.drop 42).take 6 = ["לעמלק", "וישבו", "שם", "עד", "היום", "הזה"]) ∧
    (endOfQuote = SevenNamesAndTwoJozabads.commonEnd ∧ endOfQuote.length = 6 ∧ endOfQuote.drop 2 = ["שם","עד","היום","הזה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourthSonOfIshi
