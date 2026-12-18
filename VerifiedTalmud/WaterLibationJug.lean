import VerifiedTalmud.Catalog
/-! 48a:9. Three log. Siloam. -/
namespace Talmud.WaterLibationJug
open Catalog

def words : List String := ["מתני׳", "ניסוך", "המים", "כיצד", "צלוחית", "של", "זהב", "מחזקת", "שלשה", "לוגים", "היה", "ממלא", "מן", "השילוח", "הגיעו", "לשער", "המים", "תקעו", "והריעו", "ותקעו", "עלה", "בכבש", "ופנה", "לשמאלו", "שני", "ספלים", "של", "כסף", "היו", "שם", "ר'", "יהודה", "אומר", "של", "סיד", "היו", "אלא", "שהיו", "מושחרין", "פניהם", "מפני", "היין", "ומנוקבין"]

abbrev capacity3459 : Nat := 3

theorem textualCase  :
    ((words.drop 4).take 6 = ["צלוחית", "של", "זהב", "מחזקת", "שלשה", "לוגים"]) ∧
    (capacity3459 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["היה", "ממלא", "מן", "השילוח"]) ∧
    (capacity3459 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterLibationJug
