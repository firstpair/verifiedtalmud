import VerifiedTalmud.Catalog
/-! 72a:5–7. Compare the stated Torah rule with the decree based on appearance for this case of teruma. Identify the objector and the historical reference in the reply. The report does not establish a general safety claim. -/
namespace Talmud.HunasDistinctionAndTheKozivaReport
open Catalog

def paragraph5 : List String := ["א\"ר", "הונא", "דבר", "תורה", "משוך", "אוכל", "בתרומה", "ומדבריהם", "גזרו", "עליו", "מפני", "שנראה", "כערל"]
def paragraph6 : List String := ["מיתיבי", "משוך", "צריך", "שימול", "מדרבנן", "ודקארי", "לה", "מאי", "קארי", "לה", "הא", "צריך", "קתני"]
def paragraph7 : List String := ["קטעי", "בסיפא", "ר'", "יהודה", "אומר", "לא", "ימול", "מפני", "שסכנה", "היא", "לו", "אמרו", "לו", "והלא", "הרבה", "מלו", "בימי", "בן", "כוזיבא", "והולידו", "בנים", "ובנות", "שנאמר", "(בראשית", "יז,", "יג)", "המול", "ימול", "אפי'", "מאה", "פעמים", "ואומר", "(בראשית", "יז,", "יד)", "את", "בריתי", "הפר", "לרבות", "את", "המשוך"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev voices := («rav-huna»,«rabbi-yehudah-b-ilai»,«bar-kokhba»)
abbrev eats (decree appears : Bool) := !(decree && appears)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הונא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 2 = ["ר'", "יהודה"]) else
  if p = «bar-kokhba» then decide ((words.drop 43).take 2 = ["בן", "כוזיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «bar-kokhba» = true ∧
     (words.drop 0).take 7 = ["א\"ר", "הונא", "דבר", "תורה", "משוך", "אוכל", "בתרומה"] ∧
     (words.drop 7).take 6 = ["ומדבריהם", "גזרו", "עליו", "מפני", "שנראה", "כערל"]) ∧
    (voices.1 = «rav-huna» ∧ (eats false a ≠ eats true a ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «bar-kokhba» = true ∧
     (words.drop 28).take 9 = ["ר'", "יהודה", "אומר", "לא", "ימול", "מפני", "שסכנה", "היא", "לו"] ∧
     (words.drop 37).take 8 = ["אמרו", "לו", "והלא", "הרבה", "מלו", "בימי", "בן", "כוזיבא"]) ∧
    (voices.2 = («rabbi-yehudah-b-ilai»,«bar-kokhba») ∧ «rabbi-yehudah-b-ilai» ≠ «bar-kokhba») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HunasDistinctionAndTheKozivaReport
