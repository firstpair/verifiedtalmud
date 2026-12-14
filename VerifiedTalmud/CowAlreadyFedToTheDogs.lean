import VerifiedTalmud.Catalog
/-! 33a:12–13. The first flag records that a ruling against a mishna is revoked, the second that the cow is still there to be judged again. It had been fed to the dogs. Rav Hamnuna, who raised the objection, has namesakes; Rabbi Tarfon appears only as an abbreviation. If such a ruling were revocable, the judge would have done nothing even now that the cow is gone, and no appeal to his standing as an expert would be needed. -/
namespace Talmud.CowAlreadyFedToTheDogs
open Catalog

def paragraph12 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "לרבא", "מאי", "קא", "מותיב", "רב", "המנונא", "לרב", "ששת", "מפרה", "פרה", "הרי", "האכילה", "לכלבים", "וליתא", "דתהדר"]
def paragraph13 : List String := ["הכי", "קאמר", "ליה", "אי", "אמרת", "בשלמא", "טעה", "בדבר", "משנה", "אינו", "חוזר", "אלמא", "קם", "דינא", "היינו", "דקא", "מפחיד", "ר\"ט", "וקאמר", "ליה", "איהו", "מומחה", "לב\"ד", "אתה", "ואתה", "פטור", "מלשלם", "אלא", "אי", "אמרת", "טעה", "בדבר", "משנה", "חוזר", "לימא", "ליה", "כיון", "דאילו", "הואי", "פרה", "דינך", "לאו", "דינא", "ולא", "כלום", "עבדת", "השתא", "נמי", "לא", "כלום", "עבדת"]

def words : List String := paragraph12 ++ paragraph13
abbrev retried (rulingRevocable cowStillHere : Bool) := rulingRevocable && cowStillHere
abbrev exemptAnyway (rulingRevocable cowStillHere : Bool) := rulingRevocable

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 5 = ["רב", "נחמן", "בר", "יצחק", "לרבא"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["לרבא", "מאי"]) else
  if p = «rav-sheshet» then decide ((words.drop 11).take 2 = ["לרב", "ששת"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 5 = ["הרי", "האכילה", "לכלבים", "וליתא", "דתהדר"]) ∧
    (retried r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 56).take 7 = ["כיון", "דאילו", "הואי", "פרה", "דינך", "לאו", "דינא"]) ∧
    (exemptAnyway r c = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.CowAlreadyFedToTheDogs
