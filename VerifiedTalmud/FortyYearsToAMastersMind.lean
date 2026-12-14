import VerifiedTalmud.Catalog
/-! 5b:2–3. Let s be the year of the revelation and e the year of the rebuke, with forty years between them. The bare name Rabba is read as Rabba bar Naḥmani. The flags record Torah study and acts of kindness. Rabbi Yoḥanan reads sowing as charity and water as Torah. -/
namespace Talmud.FortyYearsToAMastersMind
open Catalog

def paragraph2 : List String := ["אף", "משה", "רבינו", "לא", "רמזה", "להן", "לישראל", "אלא", "לאחר", "ארבעים", "שנה", "שנאמר", "(דברים", "כט,", "ד)", "ואולך", "אתכם", "במדבר", "ארבעים", "שנה", "וכתיב", "(דברים", "כט,", "ג)", "ולא", "נתן", "ה'", "לכם", "לב", "וגו'", "אמר", "רבה", "ש\"מ", "לא", "קאי", "איניש", "אדעתיה", "דרביה", "עד", "ארבעין", "שנין"]
def paragraph3 : List String := ["א\"ר", "יוחנן", "משום", "רבי", "בנאה", "מאי", "דכתיב", "(ישעיהו", "לב,", "כ)", "אשריכם", "זורעי", "על", "כל", "מים", "משלחי", "רגל", "השור", "והחמור", "אשריהם", "ישראל", "בזמן", "שעוסקין", "בתורה", "ובגמילות", "חסדים", "יצרם", "מסור", "בידם", "ואין", "הם", "מסורים", "ביד", "יצרם", "שנאמר", "אשריכם", "זורעי", "על", "כל", "מים", "ואין", "זריעה", "אלא", "צדקה", "שנאמר", "(הושע", "י,", "יב)", "זרעו", "לכם", "לצדקה", "וקצרו", "לפי", "חסד", "ואין", "מים", "אלא", "תורה", "שנאמר", "(ישעיהו", "נה,", "א)", "הוי", "כל", "צמא", "לכו", "למים"]

def words : List String := paragraph2 ++ paragraph3
abbrev masters (torah kindness : Bool) := torah && kindness

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 1).take 2 = ["משה", "רבינו"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 30).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 1 = ["יוחנן"]) else
  if p = «rabbi-bannaah» then decide ((words.drop 45).take 1 = ["בנאה"]) else
  false

theorem textualCase (s d e : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 15).take 5 = ["ואולך", "אתכם", "במדבר", "ארבעים", "שנה"] ∧
     (words.drop 33).take 8 = ["לא", "קאי", "איניש", "אדעתיה", "דרביה", "עד", "ארבעין", "שנין"]) ∧
    (d = 40 → e = s + d → e - s = 40 ∧ s < e) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t k : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 62).take 8 = ["בזמן", "שעוסקין", "בתורה", "ובגמילות", "חסדים", "יצרם", "מסור", "בידם"]) ∧
    (masters t k = true ↔ t = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

end Talmud.FortyYearsToAMastersMind
