import VerifiedTalmud.Catalog
/-! 83b:14–15. A true flag means the husband annulled it. Her vow is taken to depend on his consent from the start. A true flag means a tie between the two remains after the divorce. -/
namespace Talmud.VowOnHusbandsConsent
open Catalog

def paragraph14 : List String := ["הרי", "הפרת", "הבעל", "דאשה", "נודרת", "ובעל", "מיפר", "התם", "כדרב", "פנחס", "משמיה", "דרבא", "דאמר", "רב", "פנחס", "משמיה", "דרבא", "כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת"]
def paragraph15 : List String := ["נענה", "רבי", "אלעזר", "בן", "עזריה", "ואמר", "כריתות", "דבר", "הכורת", "בינו", "לבינה", "הא", "למדת", "שאין", "זה", "כריתות"]

def words : List String := paragraph14 ++ paragraph15
abbrev vowStands (annulled : Bool) := !annulled
abbrev severs (tieRemains : Bool) := !tieRemains

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas» then decide ((words.drop 9).take 1 = ["פנחס"]) else
  if p = «rava» then decide ((words.drop 10).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 26).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 17).take 7 = ["כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת"]) ∧
    (vowStands a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 30).take 5 = ["כריתות", "דבר", "הכורת", "בינו", "לבינה"]) ∧
    (severs t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.VowOnHusbandsConsent
