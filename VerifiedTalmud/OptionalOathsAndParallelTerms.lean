import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:8–9, 27a:10–11. In the exchange about Rabbi Yehuda ben Beteira’s position, model the proposed common domain by excluding both required and forbidden conduct. Interchanging the exclusions preserves it. A test using only symmetry is insensitive to which side is named first. The objection motivates a separate argument from the extra word that includes benefiting others. -/
namespace Talmud.OptionalOathsAndParallelTerms
open Catalog

def paragraph8 : List String := ["וממאי", "דקראי", "בדבר", "הרשות", "כתיבי", "דלמא", "בדבר", "מצוה", "כתיבי"]
def paragraph9 : List String := ["לא", "ס\"ד", "דבעינן", "הטבה", "דומיא", "דהרעה", "והרעה", "דומיא", "דהטבה", "דאקיש", "הרעה", "להטבה", "מה", "הטבה", "אינה", "בביטול", "מצוה", "אף", "הרעה", "אינה", "בביטול", "מצוה", "הרעה", "גופה", "הטבה", "היא"]
def paragraph10 : List String := ["ואקיש", "הטבה", "להרעה", "מה", "הרעה", "אינה", "בקיום", "מצוה", "אף", "הטבה", "אינה", "בקיום", "מצוה", "הטבה", "גופה", "הרעה", "היא"]
def paragraph11 : List String := ["אי", "הכי", "בדבר", "הרשות", "נמי", "לא", "משכחת", "לה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context27ap2 : List String := ["א\"ר", "יהודה", "בן", "בתירא", "מה", "אם", "הרשות", "שאינו", "מושבע", "עליו", "מהר", "סיני", "הרי", "הוא", "חייב", "עליו", "מצוה", "שהוא", "מושבע", "עליה", "מהר", "סיני", "אינו", "דין", "שיהא", "חייב", "עליה"]
def context27ap12 : List String := ["אלא", "מדאיצטריך", "או", "לרבות", "הטבת", "אחרים", "ש\"מ", "בדבר", "הרשות", "כתיבי", "דאי", "ס\"ד", "בדבר", "מצוה", "כתיבי", "השתא", "הרעת", "אחרים", "איתרבי", "הטבת", "אחרים", "מיבעיא"]
def optional (required forbidden : Bool) := !required && !forbidden
def paired (benefit harm : Bool) := benefit && harm
def inPassage (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((context27ap2.drop 0).take 4 = ["א\"ר", "יהודה", "בן", "בתירא"]) else
  false

theorem reciprocity (a b : Bool) :
    (inPassage «yehuda-ben-beteira-unspecified» = true ∧
     (words.drop 5).take 4 = ["דלמא", "בדבר", "מצוה", "כתיבי"] ∧
     (words.drop 21).take 5 = ["מה", "הטבה", "אינה", "בביטול", "מצוה"]) ∧
    (optional a b = optional b a ∧ optional true b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem insufficientTest (a b : Bool) :
    ((words.drop 38).take 5 = ["מה", "הרעה", "אינה", "בקיום", "מצוה"] ∧
     (words.drop 52).take 8 = ["אי", "הכי", "בדבר", "הרשות", "נמי", "לא", "משכחת", "לה"]) ∧
    (((context27ap12.drop 1).take 5 = ["מדאיצטריך", "או", "לרבות", "הטבת", "אחרים"]) ∧ (paired a b = paired b a ∧ paired true false = paired false true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OptionalOathsAndParallelTerms
