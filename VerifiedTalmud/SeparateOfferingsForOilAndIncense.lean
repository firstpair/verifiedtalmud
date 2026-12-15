import VerifiedTalmud.Catalog
/-! 3a:7–9. The flags mark compounding the anointing oil and anointing with it. The mishna lists them as separate items; Rav Naḥman bar Yitzḥak (written in abbreviation, left unnamed) infers from the order that each is its own liability. That there is a division of sin offerings between them: compounding and anointing each bring their own offering. -/
namespace Talmud.SeparateOfferingsForOilAndIncense
open Catalog

def paragraph7 : List String := ["אמר", "רנב\"י", "אף", "אנן", "נמי", "תנינא", "המפטם", "את", "השמן", "המפטם", "את", "הקטרת", "והסך", "בשמן", "המשחה"]
def paragraph8 : List String := ["ל\"ל", "דתניא", "המפטם", "את", "הקטרת", "במיצעא", "לאו", "הא", "קמ\"ל", "מה", "קטרת", "לאו", "בפני", "עצמו", "וחייבים", "עליה", "כרת", "בפני", "עצמו", "אף", "מפטם", "שמן", "וסך", "נמי", "כיון", "דלאו", "בפני", "עצמו", "חייבים", "עליו", "בפני", "עצמה"]
def paragraph9 : List String := ["וכ\"ת", "דקא", "בעי", "למיתנא", "פיטומין", "בהדי", "הדדי", "ניתנהו", "איפוך", "המפטם", "את", "הקטרת", "והמפטם", "את", "השמן", "והסך", "שמן", "המשחה", "אמאי", "פלגיה", "לשמן", "לאו", "הא", "קמשמע", "לן", "דיש", "חילוק", "חטאות", "ביניהן", "ש\"מ:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev offerings (compound anoint : Bool) : Nat := (if compound then 1 else 0) + (if anoint then 1 else 0)

theorem textualCase  :
    ((words.drop 6).take 9 = ["המפטם", "את", "השמן", "המפטם", "את", "הקטרת", "והסך", "בשמן", "המשחה"]) ∧
    (offerings true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 73).take 3 = ["חילוק", "חטאות", "ביניהן"]) ∧
    (offerings true true ≠ offerings true false ∧ offerings false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeparateOfferingsForOilAndIncense
