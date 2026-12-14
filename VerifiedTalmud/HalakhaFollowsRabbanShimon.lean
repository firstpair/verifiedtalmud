import VerifiedTalmud.Catalog
/-! 24a:16–17. The first flag marks a ruling of his in our mishna and the second one of the three listed exceptions: the guarantor, Sidon and the last proof. The first flag marks that the halakha is known to follow Rabban Shimon ben Gamliel and the second that his view on whether a mother nurses another’s young is known. -/
namespace Talmud.HalakhaFollowsRabbanShimon
open Catalog

def paragraph16 : List String := ["וכי", "תימא", "מספקא", "ליה", "אי", "הלכה", "כרשב\"ג", "אי", "כרבנן", "אי", "מספקא", "ליה", "אמאי", "פטורה", "מן", "הבכורה", "ותו", "מי", "מספקא", "ליה", "והאמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "כל", "מקום", "ששנה", "רשב\"ג", "במשנתינו", "הלכה", "כמותו", "חוץ", "מערב", "וצידן", "וראיה", "אחרונה"]
def paragraph17 : List String := ["לעולם", "פשיטא", "ליה", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "מיהו", "מספקא", "ליה", "אי", "סבר", "רבן", "שמעון", "בן", "גמליאל", "יולדת", "מרחמת", "או", "אינה", "מרחמת", "אי", "הכי", "עד", "דאשמעינן", "חזיר", "לישמעינן", "טלה", "ולמילקי", "עליה", "משום", "אותו", "ואת", "בנו"]

def words : List String := paragraph16 ++ paragraph17
abbrev followsRSBG (inOurMishna listedException : Bool) := inOurMishna && !listedException
abbrev inDoubt (halakhaKnown viewKnown : Bool) := halakhaKnown && !viewKnown

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 21).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 1 = ["יוחנן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 53).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 8 = ["במשנתינו", "הלכה", "כמותו", "חוץ", "מערב", "וצידן", "וראיה", "אחרונה"]) ∧
    (followsRSBG m e = true ↔ m = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (h v : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 40).take 11 = ["לעולם", "פשיטא", "ליה", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "מיהו", "מספקא", "ליה"]) ∧
    (inDoubt h v = true ↔ h = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases v <;> decide

end Talmud.HalakhaFollowsRabbanShimon
