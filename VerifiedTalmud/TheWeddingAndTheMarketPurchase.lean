import VerifiedTalmud.Catalog
/-! 17a:1. Beit Shammai praises qualities as they are. Beit Hillel recommends the conventional praise. The second flag represents whether the formula fits under the first school’s literal reading. The analogy concerns a completed choice. The response praises it without disparaging it to the purchaser. -/
namespace Talmud.TheWeddingAndTheMarketPurchase
open Catalog

def words : List String := ["כלה", "כמות", "שהיא", "ובית", "הלל", "אומרים", "כלה", "נאה", "וחסודה", "אמרו", "להן", "ב\"ש", "לב\"ה", "הרי", "שהיתה", "חיגרת", "או", "סומא", "אומרי'", "לה", "כלה", "נאה", "וחסודה", "והתורה", "אמרה", "(שמות", "כג,", "ז)", "מדבר", "שקר", "תרחק", "אמרו", "להם", "ב\"ה", "לב\"ש", "לדבריכם", "מי", "שלקח", "מקח", "רע", "מן", "השוק", "ישבחנו", "בעיניו", "או", "יגננו", "בעיניו", "הוי", "אומר", "ישבחנו", "בעיניו", "מכאן", "אמרו", "חכמים", "לעולם", "תהא", "דעתו", "של", "אדם", "מעורבת", "עם", "הבריות"]

abbrev formula640 (beitHillel fits : Bool) := beitHillel || fits
abbrev kind640 (praise disparage : Bool) := praise && !disparage

theorem textualCase (f : Bool) :
    ((words.drop 0).take 9 = ["כלה", "כמות", "שהיא", "ובית", "הלל", "אומרים", "כלה", "נאה", "וחסודה"]) ∧
    (formula640 false f ≠ formula640 true f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p d : Bool) :
    ((words.drop 36).take 15 = ["מי", "שלקח", "מקח", "רע", "מן", "השוק", "ישבחנו", "בעיניו", "או", "יגננו", "בעיניו", "הוי", "אומר", "ישבחנו", "בעיניו"]) ∧
    (kind640 p d = true ↔ p = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.TheWeddingAndTheMarketPurchase
