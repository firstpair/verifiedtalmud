import VerifiedTalmud.Catalog
/-! 13a:12. In Rav Yehuda’s account Hananya’s interpretation averts withdrawal. Within the stated two-factor model the intervention matters exactly when a conflict is perceived. For the three hundred jars delivered to Hananya, strictly more remain than have been used exactly until the one hundred fiftieth jar. No consumption rate is assumed. -/
namespace Talmud.HananyaOilAndScroll
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "ברם", "זכור", "אותו", "האיש", "לטוב", "וחנניה", "בן", "חזקיה", "שמו", "אלמלא", "הוא", "נגנז", "ספר", "יחזקאל", "שהיו", "דבריו", "סותרין", "דברי", "תורה", "מה", "עשה", "העלו", "לו", "ג'", "מאות", "גרבי", "שמן", "וישב", "בעלייה", "ודרשו"]

def remains (used : Nat) := 300 - used
def setAside (conflict exposition : Bool) := conflict && !exposition

def inPassage (p : Person) : Bool :=
  if p = «hananyah-b-hizkiyah-b-garon» then decide ((words.drop 8).take 3 = ["וחנניה", "בן", "חזקיה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 10 = ["אלמלא", "הוא", "נגנז", "ספר", "יחזקאל", "שהיו", "דבריו", "סותרין", "דברי", "תורה"] ∧
     (words.drop 30).take 3 = ["וישב", "בעלייה", "ודרשו"]) ∧
    (setAside c true ≠ setAside c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (used : Nat) :
    (inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 24).take 9 = ["העלו", "לו", "ג'", "מאות", "גרבי", "שמן", "וישב", "בעלייה", "ודרשו"]) ∧
    (remains used > used ↔ used < 150) := by
  refine ⟨by decide, ?_⟩
  unfold remains
  omega

end Talmud.HananyaOilAndScroll
