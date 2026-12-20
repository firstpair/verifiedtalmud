import VerifiedTalmud.Catalog
/-! 60a:12. Rava cites Rabbi Yehuda’s cup poured on the altar. Under either view, the preferred placement succeeds. A placement elsewhere in the courtyard alone separates the validity tests. Fix deliberate pouring in both tests. With a broad view of courtyard validity the argument from the preferred action still leaves a distinct case. -/
namespace Talmud.PreferableIsNotIndispensable
open Catalog

def words : List String := ["ודלמא", "משום", "דבעינן", "מצוה", "מן", "המובחר"]
def context60ap9 : List String := ["אמר", "רבא", "מודה", "רבי", "יהודה", "בדמים", "דתניא", "רבי", "יהודה", "אומר", "כוס", "אחד", "היה", "ממלא", "מדם", "התערובות", "ושופכו", "על", "גבי", "מזבח", "שאם", "ישפך", "דמו", "של", "אחת", "מהן", "נמצא", "זה", "מכשירו"]
def context60ap10 : List String := ["ואי", "סלקא", "דעתך", "סבר", "רבי", "יהודה", "כולה", "עזרה", "מיקדשא", "הא", "איתעבידא", "ליה", "מצוותיה"]
def context60ap11 : List String := ["ודלמא", "משום", "דקסבר", "שפיכה", "מכח", "האדם", "בעינן", "אם", "כן", "נשקליה", "ונשפיך", "ליה", "אדוכתיה"]


def valid (court altar broad : Bool) := altar || (court && broad)
def best (altar byHand : Bool) := altar && byHand

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context60ap9.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context60ap9.drop 3).take 2 = ["רבי", "יהודה"]) else
  false

theorem sameAction (c a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context60ap9.drop 16).take 4 = ["ושופכו", "על", "גבי", "מזבח"] ∧
     (context60ap10.drop 6).take 3 = ["כולה", "עזרה", "מיקדשא"] ∧
     (words.drop 1).take 5 = ["משום", "דבעינן", "מצוה", "מן", "המובחר"]) ∧
    (valid c a true ≠ valid c a false ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem deliberatePouring (c a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context60ap11.drop 3).take 4 = ["שפיכה", "מכח", "האדם", "בעינן"] ∧
     (words.drop 0).take 6 = ["ודלמא", "משום", "דבעינן", "מצוה", "מן", "המובחר"]) ∧
    ((valid c a true = true ∧ best a true = false) ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.PreferableIsNotIndispensable
