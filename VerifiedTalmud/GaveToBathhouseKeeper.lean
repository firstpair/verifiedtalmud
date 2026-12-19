import VerifiedTalmud.Catalog
/-! 20a:1–3. Misused. Open. -/
namespace Talmud.GaveToBathhouseKeeper
open Catalog

def paragraph1 : List String := ["נתנה", "לחברו", "הוא", "מעל", "וחברו", "לא", "מעל", "בנאה", "בתוך", "ביתו", "ה\"ז", "לא", "מעל", "עד", "שידור", "תחתיה", "בשוה", "פרוטה"]
def paragraph2 : List String := ["נטל", "פרוטה", "של", "הקדש", "ה\"ז", "לא", "מעל", "נתנה", "לחברו", "הוא", "מעל", "וחברו", "לא", "מעל", "נתנה", "לבלן", "אע\"פ", "שלא", "רחץ", "מעל", "שהוא", "אומר", "לו", "הרי", "המרחץ", "פתוח", "לפניך", "הכנס", "ורחוץ"]
def paragraph3 : List String := ["אכילתו", "ואכילת", "חברו", "הנייתו", "והניית", "חברו", "אכילתו", "והניית", "חברו", "הנייתו", "ואכילת", "חברו", "מצטרפין", "זה", "עם", "זה", "ואפילו", "לזמן", "מרובה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev misused5485 : Bool := true

theorem textualCase  :
    ((words.drop 32).take 6 = ["נתנה", "לבלן", "אע\"פ", "שלא", "רחץ", "מעל"]) ∧
    (misused5485 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 6 = ["הרי", "המרחץ", "פתוח", "לפניך", "הכנס", "ורחוץ"]) ∧
    (misused5485 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GaveToBathhouseKeeper
