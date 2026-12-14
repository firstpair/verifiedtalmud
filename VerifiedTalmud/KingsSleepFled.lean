import VerifiedTalmud.Catalog
/-! 15b:20–21. Rava reads the verse of the king himself. The other readings refer it to Heaven. The king wonders why Esther invited Haman. Only the king is sleepless in this reading. -/
namespace Talmud.KingsSleepFled
open Catalog

def paragraph20 : List String := ["בלילה", "ההוא", "נדדה", "שנת", "המלך", "אמר", "רבי", "תנחום", "נדדה", "שנת", "מלכו", "של", "עולם", "ורבנן", "אמרי", "נדדו", "עליונים", "נדדו", "תחתונים", "רבא", "אמר", "שנת", "המלך", "אחשורוש", "ממש"]
def paragraph21 : List String := ["נפלה", "ליה", "מילתא", "בדעתיה", "אמר", "מאי", "דקמן", "דזמינתיה", "אסתר", "להמן", "דלמא", "עצה", "קא", "שקלי", "עילויה", "דההוא", "גברא", "למקטליה", "הדר", "אמר", "אי", "הכי", "לא", "הוה", "גברא", "דרחים", "לי", "דהוה", "מודע", "לי", "הדר", "אמר", "דלמא", "איכא", "איניש", "דעבד", "בי", "טיבותא", "ולא", "פרעתיה", "משום", "הכי", "מימנעי", "אינשי", "ולא", "מגלו", "לי", "מיד", "ויאמר", "להביא", "את", "ספר", "הזכרונות", "דברי", "הימים"]

def words : List String := paragraph20 ++ paragraph21
abbrev sleepless (p : Person) : Bool := p = «ahasuerus»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum» then decide ((words.drop 7).take 1 = ["תנחום"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  if p = «ahasuerus» then decide ((words.drop 23).take 1 = ["אחשורוש"]) else
  if p = «esther» then decide ((words.drop 33).take 1 = ["אסתר"]) else
  if p = «haman» then decide ((words.drop 34).take 1 = ["להמן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tanchum» = true ∧
     inPassage «rava» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 19).take 6 = ["רבא", "אמר", "שנת", "המלך", "אחשורוש", "ממש"]) ∧
    (sleepless «ahasuerus» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tanchum» = true ∧
     inPassage «rava» = true ∧
     inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 32).take 3 = ["דזמינתיה", "אסתר", "להמן"]) ∧
    (∀ p : Person, sleepless p = true → p = «ahasuerus») := by
  refine ⟨by decide, ?_⟩
  intro p h; simpa [sleepless] using h

end Talmud.KingsSleepFled
