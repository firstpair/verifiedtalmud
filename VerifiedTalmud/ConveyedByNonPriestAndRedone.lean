import VerifiedTalmud.Catalog
/-! 15a:15–16. All agree that the lesser conveying does not disqualify. The dispute concerns conveying by foot. The sons of Rabbi Ḥiyya and Rabbi Yannai disagree, without the passage saying who holds which view. The second flag is the view that the conveying can be corrected. -/
namespace Talmud.ConveyedByNonPriestAndRedone
open Catalog

def paragraph15 : List String := ["אלא", "בהולכה", "זוטרתי", "כולי", "עלמא", "לא", "פליגי", "דלא", "פסלה", "כי", "פליגי", "בהולכה", "רבתי"]
def paragraph16 : List String := ["הוליכו", "זר", "והחזירו", "כהן", "וחזר", "והוליכו", "פליגי", "בה", "בני", "רבי", "חייא", "ור'", "ינאי", "חד", "אמר", "כשר", "וחד", "אמר", "פסול", "מר", "סבר", "אפשר", "לתקונה", "ומר", "סבר", "לא", "אפשר", "לתקונה"]

def words : List String := paragraph15 ++ paragraph16
abbrev inDispute (byFoot wrongIntent : Bool) := byFoot && wrongIntent
abbrev offeringFit (redoneByPriest correctable : Bool) := redoneByPriest && correctable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 25).take 3 = ["ינאי", "חד", "אמר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 1).take 8 = ["בהולכה", "זוטרתי", "כולי", "עלמא", "לא", "פליגי", "דלא", "פסלה"]) ∧
    (inDispute false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 32).take 9 = ["מר", "סבר", "אפשר", "לתקונה", "ומר", "סבר", "לא", "אפשר", "לתקונה"]) ∧
    (offeringFit true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConveyedByNonPriestAndRedone
