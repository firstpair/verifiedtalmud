import VerifiedTalmud.Catalog
/-! 134b:6–10. Do not flay. No tithes. -/
namespace Talmud.GiftsAndAbandonedVineyard
open Catalog

def paragraph6 : List String := ["והרי", "מתנות", "דלא", "טבלי", "ותניא", "מקום", "שנהגו", "למלוג", "בעגלים", "לא", "יפשיט", "את", "הזרוע"]
def paragraph7 : List String := ["להפשיט", "את", "הראש", "לא", "יפשיט", "את", "הלחי", "ואם", "אין", "שם", "כהן", "מעלין", "אותן", "בדמים", "ואוכלן", "מפני", "הפסד", "כהן"]
def paragraph8 : List String := ["שאני", "מתנות", "כהונה", "דנתינה", "כתיבא", "ביה", "השתא", "דאתית", "להכי", "תרומה", "נמי", "נתינה", "כתיבא", "ביה"]
def paragraph9 : List String := ["ואלא", "תעזוב", "יתירא", "למה", "לי"]
def paragraph10 : List String := ["לכדתניא", "המפקיר", "את", "כרמו", "ולשחר", "השכים", "ובצרו", "חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפאה", "ופטור", "מן", "המעשרות"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev tithes4987 : Bool := false

theorem textualCase  :
    ((words.drop 9).take 4 = ["לא", "יפשיט", "את", "הזרוע"]) ∧
    (tithes4987 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 57).take 8 = ["חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפאה", "ופטור", "מן", "המעשרות"]) ∧
    (tithes4987 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftsAndAbandonedVineyard
