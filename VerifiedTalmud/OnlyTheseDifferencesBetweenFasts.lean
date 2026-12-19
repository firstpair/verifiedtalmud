import VerifiedTalmud.Catalog
/-! 13b:16. The question about the middle and final fasts tests an inference from the list of differences. On an unrestricted reading a distinct but unlisted ark practice challenges exhaustiveness. In the reply at 14a:1 public activities are outside the scope of this comparison. This blocks the example without making every omission irrelevant. -/
namespace Talmud.OnlyTheseDifferencesBetweenFasts
open Catalog

def words : List String := ["ותסברא", "אין", "בין", "דוקא"]

def context13bp15 : List String := ["ולא", "והתניא", "אין", "בין", "ג'", "שניות", "לשבע", "אחרונות", "אלא", "שבאלו", "מתריעין", "ונועלין", "את", "החנויות", "הא", "לכל", "דבריהן", "זה", "וזה", "שוין", "וכי", "תימא", "הכא", "נמי", "תנא", "ושייר", "והא", "אין", "בין", "קתני"]
def context14ap1 : List String := ["והא", "שייר", "תיבה", "אי", "משום", "תיבה", "לאו", "שיורא", "הוא", "מילי", "דצינעא", "קתני", "מילי", "דבפרהסיא", "לא", "קתני"]
def omission (differs listed publicAct narrow : Bool) := differs && !listed && !(publicAct && narrow)

theorem textualCase (listed : Bool) :
    ((words.drop 0).take 4 = ["ותסברא", "אין", "בין", "דוקא"]) ∧
    (((context13bp15.drop 2).take 12 = ["אין", "בין", "ג'", "שניות", "לשבע", "אחרונות", "אלא", "שבאלו", "מתריעין", "ונועלין", "את", "החנויות"] ∧ (context14ap1.drop 0).take 3 = ["והא", "שייר", "תיבה"]) ∧ (omission true listed true false = true ↔ listed = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases listed <;> decide

theorem consequence (pub : Bool) :
    ((words.drop 1).take 3 = ["אין", "בין", "דוקא"]) ∧
    (((context13bp15.drop 2).take 12 = ["אין", "בין", "ג'", "שניות", "לשבע", "אחרונות", "אלא", "שבאלו", "מתריעין", "ונועלין", "את", "החנויות"] ∧ (context14ap1.drop 0).take 3 = ["והא", "שייר", "תיבה"] ∧ (context14ap1.drop 9).take 7 = ["מילי", "דצינעא", "קתני", "מילי", "דבפרהסיא", "לא", "קתני"]) ∧ (omission true false pub true ≠ omission true false pub false ↔ pub = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases pub <;> decide

end Talmud.OnlyTheseDifferencesBetweenFasts
