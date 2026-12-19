import VerifiedTalmud.Catalog
/-! 105a:11. In Ravina’s objection to Rav Naḥman bar Yitzḥak, honor of the daytime meal outranks honor of the night meal. The response on 105b:1 values the commandment at its proper time. This gives it first claim without deciding against later fulfillment when missed. -/
namespace Talmud.DayHonorAndTimelyKiddush
open Catalog

def words : List String := ["איתיביה", "כבוד", "יום", "וכבוד", "לילה", "כבוד", "יום", "קודם", "ואם", "אין", "לו", "אלא", "כוס", "אחד", "אומר", "עליו"]

def context105ap8 : List String := ["בעא", "מיניה", "רבינא", "מרב", "נחמן", "בר", "יצחק", "מי", "שלא", "קידש", "בערב", "שבת", "מהו", "שיקדש", "והולך", "כל", "היום", "כולו", "א\"ל", "מדאמרי", "בני", "רבי", "חייא", "מי", "שלא", "הבדיל", "במוצאי", "שבת", "מבדיל", "והולך", "כל", "השבת", "כולו", "הכא", "נמי", "מי", "שלא", "קידש", "בערב", "שבת", "מקדש", "והולך", "כל", "היום", "כולו"]
def context105bp1 : List String := ["קידוש", "היום", "מפני", "שקידוש", "היום", "קודם", "לכבוד", "יום", "(וכבוד", "לילה)", "ואם", "איתא", "לישבקיה", "עד", "למחר", "וליעביד", "ביה", "תרתי", "א\"ל", "חביבה", "מצוה", "בשעתה"]
inductive Claim where
  | nightHonor | dayHonor | timelyKiddush
  deriving DecidableEq
def priority : Claim → Nat
  | .nightHonor => 0
  | .dayHonor => 1
  | .timelyKiddush => 2
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context105ap8.drop 0).take 3 = ["בעא", "מיניה", "רבינא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context105ap8.drop 3).take 4 = ["מרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 1).take 7 = ["כבוד", "יום", "וכבוד", "לילה", "כבוד", "יום", "קודם"]) ∧
    (((context105bp1.drop 0).take 8 = ["קידוש", "היום", "מפני", "שקידוש", "היום", "קודם", "לכבוד", "יום"] ∧ (context105bp1.drop 19).take 3 = ["חביבה", "מצוה", "בשעתה"]) ∧ (priority .nightHonor < priority .dayHonor)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Claim) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 8 = ["ואם", "אין", "לו", "אלא", "כוס", "אחד", "אומר", "עליו"]) ∧
    (((context105bp1.drop 0).take 8 = ["קידוש", "היום", "מפני", "שקידוש", "היום", "קודם", "לכבוד", "יום"] ∧ (context105bp1.drop 19).take 3 = ["חביבה", "מצוה", "בשעתה"]) ∧ ((∀ c, priority c ≤ priority x) ↔ x = .timelyKiddush)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have top := h .timelyKiddush
    cases x <;> simp [priority] at *
  · rintro rfl c
    cases c <;> decide

end Talmud.DayHonorAndTimelyKiddush
