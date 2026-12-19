import VerifiedTalmud.Catalog
/-! 45b:1, 45b:5–7. For a witnessed deposit suppose return also requires witnesses. An unobserved item and bare assertion of return would then be insufficient. Following the retraction, an unsupported return defense can succeed in this respect exactly when the item has not been seen in the craftsman’s possession. -/
namespace Talmud.ReturnOfTheCraftsmansDeposit
open Catalog

def paragraph1 : List String := ["המפקיד", "אצל", "חבירו", "בעדים", "אינו", "צריך", "להחזיר", "לו", "בעדים", "לא", "ס\"ד", "אלא", "המפקיד", "אצל", "חבירו", "בעדים", "צריך", "להחזיר", "לו", "בעדים"]
def paragraph5 : List String := ["קתני", "מיהת", "רישא", "ראה", "היכי", "דמי", "אי", "דאיכא", "עדים", "למה", "לי", "ראה", "ניתי", "עדים", "ונשקול", "אלא", "לאו", "דליכא", "עדים", "וכי", "ראה", "מיהא", "תפיס", "ליה"]
def paragraph6 : List String := ["לא", "לעולם", "דאיכא", "עדים", "והוא", "דראה"]
def paragraph7 : List String := ["והא", "את", "הוא", "דאמרת", "המפקיד", "אצל", "חבירו", "בעדים", "צריך", "לפורעו", "בעדים", "אמר", "ליה", "הדרי", "בי"]

def words : List String := paragraph1 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context45ap9 : List String := ["אמר", "ליה", "רבה", "מי", "סברת"]
def context45bp2 : List String := ["מיתיבי", "אביי", "ראה", "עבדו", "ביד", "אומן", "וטליתו", "ביד", "כובס", "אומר", "לו", "מה", "טיבו", "אצלך", "אתה", "מכרתו", "לי", "אתה", "נתתו", "לי", "במתנה", "לא", "אמר", "כלום", "בפני", "אמרת", "לו", "למוכרו", "וליתנו", "לו", "במתנה", "דבריו", "קיימין"]
def returnDefense (observed requiresWitnesses witnessed : Bool) :=
  !observed && (!requiresWitnesses || witnessed)
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context45ap9.drop 0).take 3 = ["אמר", "ליה", "רבה"]) else
  if p = «abaye» then decide ((context45bp2.drop 0).take 2 = ["מיתיבי", "אביי"]) else
  false

theorem firstView  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 4 = ["צריך", "להחזיר", "לו", "בעדים"]) ∧
    (returnDefense false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem retraction (seen : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 29).take 3 = ["למה", "לי", "ראה"] ∧
     (words.drop 48).take 2 = ["והוא", "דראה"] ∧
     (words.drop 61).take 4 = ["אמר", "ליה", "הדרי", "בי"]) ∧
    (returnDefense seen false false = !seen) := by
  refine ⟨by decide, ?_⟩
  cases seen <;> decide

end Talmud.ReturnOfTheCraftsmansDeposit
