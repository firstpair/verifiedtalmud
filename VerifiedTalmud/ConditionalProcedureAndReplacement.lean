import VerifiedTalmud.Catalog
/-! 45b:3, 45b:4, 45b:5. In Rabbi Shimon ben Elazar’s report distinguish two stages by participant count. One continuing participant explains the singular description while the earlier stage has a second participant. Distinguish providing for a fallback from invoking it. When no need arose, the report of no instance is compatible with either specification. The text describes burial of used items and preparation of replacements. Rav Pappa clarifies the burial location. For a stock sufficient for what was used, exactly one replacement per item preserves its size. -/
namespace Talmud.ConditionalProcedureAndReplacement
open Catalog

def paragraph3 : List String := ["אלא", "דמדלי", "לה", "בהדי", "חבריה", "ושדי", "לה", "איהו", "כי", "היכי", "דתיתי", "מרזיא:"]
def paragraph4 : List String := ["ואם", "לאו", "רגימתו", "כו':", "והתניא", "מעולם", "לא", "שנה", "בה", "אדם", "מי", "קאמינא", "דעביד", "דאי", "מיצריך", "קאמינא"]
def paragraph5 : List String := ["אמר", "מר", "אבן", "היתה", "כו'", "והתניא", "אחת", "אבן", "שנסקל", "בה", "ואחת", "עץ", "שנתלה", "עליו", "ואחד", "סייף", "שנהרג", "בו", "ואחד", "סודר", "שנחנק", "בו", "כולן", "נקברין", "עמו", "לא", "צריכא", "דמתקני", "ומייתי", "אחריני", "חלופייהו"]
def context45bp2 : List String := ["ואם", "לאו", "עד", "השני", "נוטל", "את", "האבן:", "נוטל", "והתניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "אבן", "היתה", "שם", "משוי", "שני", "בני", "אדם", "נוטלה", "ונותנה", "על", "לבו", "אם", "מת", "בה", "יצא", "וליטעמיך", "תיקשי", "לך", "היא", "גופא", "משוי", "שני", "בני", "אדם", "נוטלה", "ונותנה", "על", "לבו"]
def context45bp6 : List String := ["נקברין", "עמו", "והתניא", "אין", "נקברין", "עמו", "אמר", "רב", "פפא", "מאי", "עמו", "עמו", "בתפיסתו"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

def invoked (provided necessary : Bool) := provided && necessary
def stockAfter (stock used replenished : Nat) := stock - used + replenished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((context45bp2.drop 9).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  if p = «rav-pappa» then decide ((context45bp6.drop 6).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem separateRoles (participants continuing : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (context45bp2.drop 17).take 4 = ["משוי", "שני", "בני", "אדם"] ∧
     (words.drop 3).take 2 = ["בהדי", "חבריה"] ∧
     (words.drop 7).take 1 = ["איהו"]) ∧
    (participants = 2 → continuing = 1 → participants - continuing = 1 ∧ continuing < participants) := by
  refine ⟨by decide, ?_⟩
  omega

theorem contingency (n : Bool) :
    ((words.drop 17).take 5 = ["מעולם", "לא", "שנה", "בה", "אדם"] ∧
     (words.drop 25).take 3 = ["דאי", "מיצריך", "קאמינא"]) ∧
    (invoked true n = invoked false n ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem replacement (s u r : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 50).take 3 = ["כולן", "נקברין", "עמו"] ∧
     (words.drop 55).take 4 = ["דמתקני", "ומייתי", "אחריני", "חלופייהו"]) ∧
    (u ≤ s → (stockAfter s u r = s ↔ r = u)) := by
  refine ⟨by decide, ?_⟩
  unfold stockAfter
  omega

end Talmud.ConditionalProcedureAndReplacement
