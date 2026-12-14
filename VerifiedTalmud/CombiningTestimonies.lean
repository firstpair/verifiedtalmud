import VerifiedTalmud.Catalog
/-! 32a:5–6. The first flag marks witnesses who saw the event separately and the second the view of Rabbi Yehoshua ben Korḥa, who combines them. The first flag marks witnesses heard together and the second Rabbi Natan’s view, who hears one today and the other tomorrow. -/
namespace Talmud.CombiningTestimonies
open Catalog

def paragraph5 : List String := ["מתקיף", "לה", "רב", "אשי", "אי", "הכי", "מאי", "איריא", "חד", "אפילו", "בתרי", "נמי", "אלא", "אמר", "רב", "אשי", "דכולי", "עלמא", "לא", "חיישינן", "לזילותא", "דבי", "דינא", "והכא", "בלצרף", "עדות", "קא", "מיפלגי", "ובפלוגתא", "דהני", "תנאי"]
def paragraph6 : List String := ["דתניא", "לעולם", "אין", "עדותן", "מצטרפת", "עד", "שיראו", "שניהן", "כאחד", "ר'", "יהושע", "בן", "קרחה", "אומר", "אפילו", "בזה", "אחר", "זה", "אין", "עדותן", "מתקיימת", "בבית", "דין", "עד", "שיעידו", "שניהם", "כאחד", "ר'", "נתן", "אומר", "שומעין", "דבריו", "של", "זה", "היום", "ולכשיבא", "חבירו", "למחר", "שומעין", "דבריו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev combine (sawSeparately joshuaView : Bool) := !sawSeparately || joshuaView
abbrev heard (sameSession natanView : Bool) := sameSession || natanView

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 41).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 59).take 1 = ["נתן"]) else
  false

theorem textualCase (s j : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 23).take 5 = ["והכא", "בלצרף", "עדות", "קא", "מיפלגי"]) ∧
    (combine s j = false ↔ s = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

theorem consequence (t n : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 61).take 8 = ["שומעין", "דבריו", "של", "זה", "היום", "ולכשיבא", "חבירו", "למחר"]) ∧
    (heard t n = false ↔ t = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.CombiningTestimonies
