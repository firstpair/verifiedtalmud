import VerifiedTalmud.Catalog
/-! 16b:12. Model Beit Shammai’s descriptive praise by allowing the customary formula when it fits literally and choosing a specific merit otherwise. Beit Hillel uses the customary formula throughout. The disagreement therefore concerns the case raised in the objection from truthfulness. Beit Hillel’s analogy favors a gracious response to the recipient even where the speaker’s appraisal differs. Compare stability of this modeled choice under a change of appraisal, without ruling on other speech. -/
namespace Talmud.PraiseBeforeTheBride
open Catalog

def words : List String := ["תנו", "רבנן", "כיצד", "מרקדין", "לפני", "הכלה", "בית", "שמאי", "אומרים"]
def context17ap1 : List String := ["כלה", "כמות", "שהיא", "ובית", "הלל", "אומרים", "כלה", "נאה", "וחסודה", "אמרו", "להן", "ב\"ש", "לב\"ה", "הרי", "שהיתה", "חיגרת", "או", "סומא", "אומרי'", "לה", "כלה", "נאה", "וחסודה", "והתורה", "אמרה", "(שמות", "כג,", "ז)", "מדבר", "שקר", "תרחק", "אמרו", "להם", "ב\"ה", "לב\"ש", "לדבריכם", "מי", "שלקח", "מקח", "רע", "מן", "השוק", "ישבחנו", "בעיניו", "או", "יגננו", "בעיניו", "הוי", "אומר", "ישבחנו", "בעיניו", "מכאן", "אמרו", "חכמים", "לעולם", "תהא", "דעתו", "של", "אדם", "מעורבת", "עם", "הבריות"]


inductive Praise where
  | specific | customary
  deriving DecidableEq
open Praise
def formula (hillel fits : Bool) :=
  if hillel || fits then customary else specific

theorem pointsOfAgreement (f : Bool) :
    ((context17ap1.drop 0).take 9 = ["כלה", "כמות", "שהיא", "ובית", "הלל", "אומרים", "כלה", "נאה", "וחסודה"] ∧
     (context17ap1.drop 28).take 3 = ["מדבר", "שקר", "תרחק"] ∧
     (words.drop 2).take 7 = ["כיצד", "מרקדין", "לפני", "הכלה", "בית", "שמאי", "אומרים"]) ∧
    (formula true f = formula false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem analogy (h : Bool) :
    ((context17ap1.drop 0).take 9 = ["כלה", "כמות", "שהיא", "ובית", "הלל", "אומרים", "כלה", "נאה", "וחסודה"] ∧
     (context17ap1.drop 36).take 11 = ["מי", "שלקח", "מקח", "רע", "מן", "השוק", "ישבחנו", "בעיניו", "או", "יגננו", "בעיניו"] ∧
     (words.drop 0).take 6 = ["תנו", "רבנן", "כיצד", "מרקדין", "לפני", "הכלה"]) ∧
    (formula h true = formula h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PraiseBeforeTheBride
