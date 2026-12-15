import VerifiedTalmud.Catalog
/-! 19b:5–6. The fine points of the Torah, the fine points of the scribes, and what the scribes would later innovate, namely the reading of the Megilla. The first flag is a scribal rule, the second a later innovation; either was shown. Everyone except a deaf person, an imbecile and a minor; Rabbi Yehuda declares a minor fit. The last flag says Rabbi Yehuda’s view is followed. -/
namespace Talmud.MegillaShownToMosesAndTheMinor
open Catalog

def paragraph5 : List String := ["ואמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מאי", "דכתיב", "(דברים", "ט,", "י)", "ועליהם", "ככל", "הדברים", "אשר", "דבר", "ה'", "עמכם", "בהר", "מלמד", "שהראהו", "הקב\"ה", "למשה", "דקדוקי", "תורה", "ודקדוקי", "סופרים", "ומה", "שהסופרים", "עתידין", "לחדש", "ומאי", "ניהו", "מקרא", "מגילה:"]
def paragraph6 : List String := ["מתני׳", "הכל", "כשרין", "לקרות", "את", "המגילה", "חוץ", "מחרש", "שוטה", "וקטן", "ר'", "יהודה", "מכשיר", "בקטן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev shownAtSinai (scribalRule laterInnovation : Bool) : Bool := scribalRule || laterInnovation
abbrev fitReader (deaf imbecile minor yehudaView : Bool) : Bool := !deaf && !imbecile && (!minor || yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «moses» then decide ((words.drop 22).take 2 = ["הקב\"ה", "למשה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 3 = ["ר'", "יהודה", "מכשיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 4 = ["ומה", "שהסופרים", "עתידין", "לחדש"]) ∧
    (shownAtSinai false true = true ∧ shownAtSinai s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i m y : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 4 = ["חוץ", "מחרש", "שוטה", "וקטן"]) ∧
    (fitReader false false true true = true ∧ fitReader false false true false = false ∧ fitReader true i m y = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases m <;> cases y <;> decide

end Talmud.MegillaShownToMosesAndTheMinor
