import VerifiedTalmud.Catalog
/-! 90a:9. Use the edition’s distinction between a ground for divorce and a duty on evidence of misconduct. An ordinary shortcoming alone supplies the first without the second at any witness count. Hold misconduct fixed and vary testimony. The wider reading already permits divorce here. The obligation first arises on reaching two witnesses. -/
namespace Talmud.TwoReadingsOfErvatDavar
open Catalog

def words : List String := ["וב\"ה", "להכי", "כתיב", "ערות", "דבר", "דמשמע", "הכי", "ומשמע", "הכי:"]
def context90ap6 : List String := ["אמרו", "להם", "ב\"ה", "אם", "נאמר", "ערות", "ולא", "נאמר", "דבר", "הייתי", "אומר", "משום", "ערוה", "תצא", "משום", "דבר", "לא", "תצא", "לכך", "נאמר", "דבר", "ואילו", "נאמר", "דבר", "ולא", "נאמר", "ערות", "הייתי", "אומר", "משום", "דבר", "תנשא", "לאחר", "ומשום", "ערוה", "לא", "תנשא", "לאחר", "לכך", "נאמר", "ערות"]
def context90ap7 : List String := ["וב\"ש", "האי", "דבר", "מאי", "עבדי", "ליה", "נאמר", "כאן", "דבר", "ונאמר", "להלן", "דבר", "(דברים", "יט,", "טו)", "על", "פי", "שני", "עדים", "או", "על", "פי", "שלשה", "עדים", "יקום", "דבר", "מה", "להלן", "בשני", "עדים", "אף", "כאן", "בשני", "עדים"]
def context90ap8 : List String := ["וב\"ה", "מי", "כתיב", "ערוה", "בדבר", "וב\"ש", "מי", "כתיב", "או", "ערוה", "או", "דבר"]


def ground (misconduct other : Bool) := misconduct || other
def compelled (misconduct : Bool) (witnesses : Nat) := misconduct = true ∧ 2 ≤ witnesses

theorem distinction :
    ((context90ap6.drop 14).take 7 = ["משום", "דבר", "לא", "תצא", "לכך", "נאמר", "דבר"] ∧
     (context90ap7.drop 26).take 8 = ["מה", "להלן", "בשני", "עדים", "אף", "כאן", "בשני", "עדים"] ∧
     (words.drop 0).take 5 = ["וב\"ה", "להכי", "כתיב", "ערות", "דבר"]) ∧
    (ground false true = true ∧ ∀ n, ¬ compelled false n) := by
  refine ⟨by decide, ?_⟩
  simp [ground, compelled]

theorem threshold (n : Nat) :
    ((context90ap7.drop 26).take 8 = ["מה", "להלן", "בשני", "עדים", "אף", "כאן", "בשני", "עדים"] ∧
     (context90ap8.drop 6).take 6 = ["מי", "כתיב", "או", "ערוה", "או", "דבר"] ∧
     (words.drop 5).take 4 = ["דמשמע", "הכי", "ומשמע", "הכי:"]) ∧
    (ground true false = true ∧ ((¬ compelled true n ∧ compelled true (n+1)) ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [ground, compelled] <;> omega

end Talmud.TwoReadingsOfErvatDavar
