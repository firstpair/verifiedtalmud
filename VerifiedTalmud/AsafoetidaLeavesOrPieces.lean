import VerifiedTalmud.Catalog
/-! 58b:14–16. Shmuel’s ruling is read, after the resolution, as speaking of pieces. A true flag marks leaves, which do not pierce the intestines. -/
namespace Talmud.AsafoetidaLeavesOrPieces
open Catalog

def paragraph14 : List String := ["גמ׳", "אמר", "שמואל", "הלעיטה", "חלתית", "טרפה", "מ\"ט", "דמינקבה", "להו", "למעיינה"]
def paragraph15 : List String := ["מתיב", "רב", "שיזבי", "אחוזת", "הדם", "והמעושנת", "ושאכלה", "הרדופני", "ושאכלה", "צואת", "תרנגולים", "ושתת", "מים", "הרעים", "הלעיטה", "תיעה", "חלתית", "ופלפלין", "אכלה", "סם", "המות", "כשרה", "הכישה", "נחש", "או", "שנשכה", "כלב", "שוטה", "מותרת", "משום", "טרפה", "ואסורה", "משום", "סכנת", "נפשות", "קשיא", "חלתית", "אחלתית", "קשיא", "סם", "המות", "אסם", "המות"]
def paragraph16 : List String := ["חלתית", "אחלתית", "לא", "קשיא", "כאן", "בעלין", "כאן", "בקרטין", "סם", "המות", "אסם", "המות", "לא", "קשיא", "הא", "דידה", "הא", "דאדם", "סם", "המות", "דבהמה", "היינו", "הרדופני", "תרי", "גווני", "סם", "המות"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev tereifa (leaves : Bool) := !leaves

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav-sheizvi» then decide ((words.drop 11).take 2 = ["רב", "שיזבי"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheizvi» = true ∧
     (words.drop 3).take 3 = ["הלעיטה", "חלתית", "טרפה"]) ∧
    (tereifa false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-sheizvi» = true ∧
     (words.drop 57).take 4 = ["כאן", "בעלין", "כאן", "בקרטין"]) ∧
    (tereifa l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AsafoetidaLeavesOrPieces
