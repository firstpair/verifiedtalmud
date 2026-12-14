import VerifiedTalmud.Catalog
/-! 6a:11–13. The argument holds only for prohibitions without any permitted exception. Rav Aḥa son of Rava asks Rav Ashi what the exception is; a blemished bird is likewise permitted, so pinching a burnt offering does not distinguish the tereifa. -/
namespace Talmud.TereifaPermittedException
open Catalog

def paragraph11 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הותרו", "מכללן", "תאמר", "בטריפה", "שהותרה", "מכללה"]
def paragraph12 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "טרפה", "שהותרה", "מכללה", "מאי", "היא", "אילימא", "מליקה", "דעולת", "העוף", "לגבוה", "בעל", "מום", "נמי", "בעופות", "אשתרויי", "אשתרי", "תמות", "וזכרות", "בבהמה", "ואין", "תמות", "וזכרות", "בעופות"]
def paragraph13 : List String := ["אלא", "מליקה", "דחטאת", "העוף", "לכהנים", "כהנים", "משולחן", "גבוה", "קא", "זכו"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev derivable (permittedException : Bool) := !permittedException

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 14).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 8).take 4 = ["תאמר", "בטריפה", "שהותרה", "מכללה"]) ∧
    (derivable true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 6 = ["בעל", "מום", "נמי", "בעופות", "אשתרויי", "אשתרי"]) ∧
    (derivable e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TereifaPermittedException
