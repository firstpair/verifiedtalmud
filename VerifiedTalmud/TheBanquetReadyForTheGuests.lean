import VerifiedTalmud.Catalog
/-! 38a:14. The palace is complete and the meal ready before the guests arrive. This illustrates the late creation of humanity. Both sequences place preparation immediately before the invitation or admission. -/
namespace Talmud.TheBanquetReadyForTheGuests
open Catalog

def words : List String := ["דבר", "אחר", "כדי", "שיכנס", "לסעודה", "מיד", "משל", "למלך", "בשר", "ודם", "שבנה", "פלטרין", "ושיכללן", "והתקין", "סעודה", "ואחר", "כך", "הכניס", "אורחין", "שנא'", "(משלי", "ט,", "א)", "חכמת", "בנתה", "ביתה", "חצבה", "עמודיה", "שבעה", "(משלי", "ט,", "ב)", "טבחה", "טבחה", "מסכה", "יינה", "אף", "ערכה", "שולחנה", "(משלי", "ט,", "ג)", "שלחה", "נערותיה", "תקרא", "על", "גפי", "מרומי", "קרת"]

abbrev feast457 := ["build","finish","prepare","admit"]
abbrev wisdom457 := ["house","table","call"]

theorem textualCase  :
    ((words.drop 2).take 4 = ["כדי", "שיכנס", "לסעודה", "מיד"] ∧
     (words.drop 10).take 9 = ["שבנה", "פלטרין", "ושיכללן", "והתקין", "סעודה", "ואחר", "כך", "הכניס", "אורחין"]) ∧
    (feast457.take 3 = ["build","finish","prepare"] ∧ feast457.drop 3 = ["admit"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["חכמת", "בנתה", "ביתה"] ∧
     (words.drop 36).take 3 = ["אף", "ערכה", "שולחנה"] ∧
     (words.drop 42).take 3 = ["שלחה", "נערותיה", "תקרא"]) ∧
    (wisdom457.drop 1 = ["table","call"] ∧ feast457.drop 2 = ["prepare","admit"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBanquetReadyForTheGuests
