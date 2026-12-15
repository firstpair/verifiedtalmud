import VerifiedTalmud.Catalog
/-! 40b:3–5. The synagogue attendant gives it to the head of the synagogue, he to the deputy High Priest, and the deputy to the High Priest: three hands before his. Eight: Torah, Temple service, thanksgiving, forgiveness, the Temple, Israel, the priests and Jerusalem. -/
namespace Talmud.EightBlessingsOfTheHighPriest
open Catalog

def paragraph3 : List String := ["מתני׳", "ברכות", "כהן", "גדול", "כיצד", "חזן", "הכנסת", "נוטל", "ספר", "תורה", "ונותנה", "לו", "לראש", "הכנסת", "וראש", "הכנסת", "נותנה", "לסגן", "והסגן", "נותנה", "לכהן", "גדול"]
def paragraph4 : List String := ["וכ\"ג", "עומד", "ומקבל", "וקורא", "(ויקרא", "טז,", "א)", "אחרי", "מות", "(ויקרא", "כג,", "כז)", "ואך", "בעשור", "וגולל", "את", "התורה", "ומניחה", "בחיקו", "ואומר", "יתר", "ממה", "שקריתי", "לפניכם", "כתוב", "כאן", "(במדבר", "כט,", "ז)", "ובעשור", "שבחומש", "הפקודים", "קורא", "על", "פה"]
def paragraph5 : List String := ["ומברך", "עליה", "שמנה", "ברכות", "על", "התורה", "ועל", "העבודה", "ועל", "ההודייה", "ועל", "מחילת", "העון", "ועל", "המקדש", "ועל", "ישראל", "ועל", "הכהנים", "ועל", "ירושלים", "והשאר", "תפלה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev handsBeforeHighPriest : Nat := 3
abbrev blessings : Nat := 8

theorem textualCase  :
    ((words.drop 5).take 9 = ["חזן", "הכנסת", "נוטל", "ספר", "תורה", "ונותנה", "לו", "לראש", "הכנסת"]) ∧
    (handsBeforeHighPriest = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 57).take 4 = ["ומברך", "עליה", "שמנה", "ברכות"]) ∧
    (blessings = 8 ∧ blessings = handsBeforeHighPriest + 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightBlessingsOfTheHighPriest
