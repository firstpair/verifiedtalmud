import VerifiedTalmud.Catalog
/-! 29a:5–7. The first flag selects Rabbi Yehuda’s view. He permits a vessel that is not kept for measuring. On the Rabbis’ view the test is whether he acts as on a weekday. -/
namespace Talmud.MeasuringVesselContradictions
open Catalog

def paragraph5 : List String := ["אלמא", "גבי", "שמחת", "יום", "טוב", "ר'", "יהודה", "לחומרא", "ורבנן", "לקולא", "והא", "אפכא", "שמעינן", "להו", "דתנן", "רבי", "יהודה", "אומר", "שוקל", "אדם", "בשר", "כנגד", "הכלי", "וכנגד", "הקופיץ", "וחכמים", "אומרים", "אין", "משגיחין", "בכף", "מאזנים", "כל", "עיקר", "אלמא", "ר'", "יהודה", "לקולא", "ורבנן", "לחומרא", "קשיא", "דר'", "יהודה", "אדר'", "יהודה", "קשיא", "דרבנן", "אדרבנן"]
def paragraph6 : List String := ["דר'", "יהודה", "אדר'", "יהודה", "לא", "קשיא", "התם", "בשאינו", "עומד", "למדה", "הכא", "בעומד", "למדה"]
def paragraph7 : List String := ["דרבנן", "אדרבנן", "נמי", "לא", "קשיא", "התם", "קא", "עביד", "כדעבדין", "בחול", "הכא", "לא", "קא", "עביד", "כדעבדין", "בחול"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev allowedUse (yehuda designatedForMeasure weekdayManner : Bool) := if yehuda then !designatedForMeasure else !weekdayManner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  false

theorem textualCase (d w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 3 = ["בשאינו", "עומד", "למדה"]) ∧
    (allowedUse true d w = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem consequence (d w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 71).take 5 = ["לא", "קא", "עביד", "כדעבדין", "בחול"]) ∧
    (allowedUse false d w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.MeasuringVesselContradictions
