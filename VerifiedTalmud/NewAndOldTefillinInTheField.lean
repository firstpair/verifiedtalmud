import VerifiedTalmud.Catalog
/-! 97a:1–2. The first flag records new tefillin; the second Rabbi Yehuda’s view. Rabbi Meir permits both, since a person takes the trouble to knot them. Old tefillin have straps that are knotted; new ones have straps not yet knotted. The teacher, the father of Shmuel bar Rav Yitzḥak, has no catalog entry. -/
namespace Talmud.NewAndOldTefillinInTheField
open Catalog

def paragraph1 : List String := ["אחד", "חדשות", "ואחד", "ישנות", "דברי", "רבי", "מאיר", "רבי", "יהודה", "אוסר", "בחדשות", "ומתיר", "בישנות", "אלמא", "מר", "סבר", "טרח", "איניש", "ומר", "סבר", "לא", "טרח", "איניש:"]
def paragraph2 : List String := ["(שיצ\"י", "עצב\"י", "סימן):", "והשתא", "דתני", "אבוה", "דשמואל", "בר", "רב", "יצחק", "אלו", "הן", "ישנות", "כל", "שיש", "בהן", "רצועות", "ומקושרות", "חדשות", "יש", "בהן", "רצועות", "ולא", "מקושרות", "דכולי", "עלמא", "לא", "טרח", "איניש"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayBringIn (isNew yehudaView : Bool) := !(yehudaView && isNew)
abbrev isOld (straps knotted : Bool) := straps && knotted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 4 = ["רבי", "יהודה", "אוסר", "בחדשות"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 6 = ["רבי", "יהודה", "אוסר", "בחדשות", "ומתיר", "בישנות"]) ∧
    (mayBringIn n false = true ∧ mayBringIn true true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 35).take 6 = ["ישנות", "כל", "שיש", "בהן", "רצועות", "ומקושרות"]) ∧
    (isOld s false = false ∧ isOld true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NewAndOldTefillinInTheField
