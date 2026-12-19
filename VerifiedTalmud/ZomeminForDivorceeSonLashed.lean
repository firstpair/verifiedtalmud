import VerifiedTalmud.Catalog
/-! 2a:1–4. Not done. Forty lashes. -/
namespace Talmud.ZomeminForDivorceeSonLashed
open Catalog

def paragraph1 : List String := ["מתני׳", "כיצד", "העדים", "נעשים", "זוממין", "מעידין", "אנו", "באיש", "פלוני", "שהוא", "בן", "גרושה", "או", "בן", "חלוצה", "אין", "אומרים", "יעשה", "זה", "בן", "גרושה", "או", "בן", "חלוצה", "תחתיו", "אלא", "לוקה", "ארבעים"]
def paragraph2 : List String := ["מעידין", "אנו", "באיש", "פלוני", "שהוא", "חייב", "לגלות", "אין", "אומרים", "יגלה", "זה", "תחתיו", "אלא", "לוקה", "ארבעים:"]
def paragraph3 : List String := ["גמ׳", "הא", "כיצד", "אין", "העדים", "נעשים", "זוממין", "מיבעי", "ליה", "ועוד", "מדקתני", "לקמן", "אבל", "אמרו", "להם", "היאך", "אתם", "מעידין", "שהרי", "באותו", "היום", "אתם", "הייתם", "עמנו", "במקום", "פלוני", "הרי", "אלו", "זוממין", "(מכלל", "דאלו", "אין", "זוממין)"]
def paragraph4 : List String := ["תנא", "התם", "קאי", "כל", "הזוממין", "מקדימין", "לאותה", "מיתה", "חוץ", "מזוממי", "בת", "כהן", "ובועלה", "שאין", "מקדימין", "לאותה", "מיתה", "אלא", "למיתה", "אחרת"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev lashes5262 : Nat := 40

theorem textualCase  :
    ((words.drop 15).take 6 = ["אין", "אומרים", "יעשה", "זה", "בן", "גרושה"]) ∧
    (lashes5262 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["אלא", "לוקה", "ארבעים"]) ∧
    (lashes5262 = 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZomeminForDivorceeSonLashed
