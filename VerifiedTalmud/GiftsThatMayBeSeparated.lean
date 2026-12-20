import VerifiedTalmud.Catalog
/-! 12b:6. Beit Hillel identify permission to separate as an independent distinction. Hold the priestly destination fixed. The objection to delivery based on forbidden separation singles out ordinary teruma in this comparison. In comparing the mishna with Rabbi Yehuda’s account, Rava distinguishes ability to separate the gifts from the actual slaughter date. A same-day separation is consistent with either day of slaughter in this two-day model. -/
namespace Talmud.GiftsThatMayBeSeparated
open Catalog

def words : List String := ["אמרו", "להם", "בית", "הלל", "לא", "אם", "אמרתם", "בתרומה", "שאינו", "זכאי", "בהרמתה", "תאמרו", "במתנות", "שזכאי", "בהרמתן:"]
def context12bp7 : List String := ["גמ׳", "קא", "סלקא", "דעתך", "שהורמו", "מהיום", "ושנשחטו", "מהיום", "ושהורמו", "מאמש", "ושנשחטו", "מאמש", "מני", "מתניתין", "לא", "רבי", "יוסי", "ולא", "רבי", "יהודה", "אלא", "אחרים", "דתניא", "אמר", "רבי", "יהודה", "לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "המתנות", "שהורמו", "מערב", "יום", "טוב", "שמוליכין", "עם", "המתנות", "שהורמו", "מהיום", "ושנשחטו", "מהיום", "לא", "נחלקו", "אלא", "להוליכן", "בפני", "עצמן", "שבית", "שמאי", "אומרים", "אין", "מוליכין", "ובית", "הלל", "אומרים", "מוליכין"]
def context12bp11 : List String := ["אמר", "רבא", "מי", "קתני", "שהורמו", "מהיום", "ושנשחטו", "מהיום", "שהורמו", "קתני", "ולעולם", "שחיטתן", "מאמש", "לימא", "רבי", "יהודה", "היא", "ולא", "אחרים", "אפילו", "תימא", "אחרים", "ובהנך", "דנשחטו", "מאמש"]
def context12bp5 : List String := ["אמרו", "להם", "בית", "שמאי", "גזרה", "שוה", "חלה", "ומתנות", "מתנה", "לכהן", "ותרומה", "מתנה", "לכהן", "כשם", "שאין", "מוליכין", "את", "התרומה", "כך", "אין", "מוליכין", "את", "המתנות"]
def context12bp4 : List String := ["מתני׳", "בש\"א", "אין", "מוליכין", "חלה", "ומתנות", "לכהן", "ביום", "טוב", "בין", "שהורמו", "מאמש", "בין", "שהורמו", "מהיום", "ובית", "הלל", "מתירין"]


def restriction (priestly maySeparate : Bool) := priestly && !maySeparate
def consistent (slaughterToday separatedToday : Bool) := !slaughterToday || separatedToday

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context12bp7.drop 23).take 3 = ["אמר", "רבי", "יהודה"]) else
  if p = «rava» then decide ((context12bp11.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem analogy (maySeparate : Bool) :
    ((context12bp5.drop 6).take 7 = ["חלה", "ומתנות", "מתנה", "לכהן", "ותרומה", "מתנה", "לכהן"] ∧
     (context12bp4.drop 9).take 6 = ["בין", "שהורמו", "מאמש", "בין", "שהורמו", "מהיום"] ∧
     (words.drop 4).take 7 = ["לא", "אם", "אמרתם", "בתרומה", "שאינו", "זכאי", "בהרמתה"]) ∧
    (restriction true maySeparate = true ↔ maySeparate = false) := by
  refine ⟨by decide, ?_⟩
  cases maySeparate <;> decide

theorem dates (today : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["תאמרו", "במתנות", "שזכאי", "בהרמתן:"]) ∧
    (consistent today true = true ∧ (consistent today false = true ↔ today = false)) := by
  refine ⟨by decide, ?_⟩
  cases today <;> decide

end Talmud.GiftsThatMayBeSeparated
