import VerifiedTalmud.Catalog
/-! 5a:30. The reply continues on 5b:1. In an ordinary subtraction model the twelve log remain intact before any use. The report on 5b:1 says all the oil remains. The simple model assumes positive consumption in whole log with no replenishment, which would leave less. -/
namespace Talmud.YehudaTwelveLog
open Catalog

def words : List String := ["אמר", "לו", "ר'", "יהודה"]

def context5bp1 : List String := ["וכי", "נס", "אחד", "נעשה", "בשמן", "המשחה", "והלא", "נסים", "הרבה", "נעשו", "בו", "מתחלתו", "ועד", "סופו", "תחלתו", "לא", "היה", "אלא", "י\"ב", "לוג", "ובו", "נמשח", "המשכן", "וכליו", "ואהרן", "ובניו", "כל", "שבעת", "ימי", "המלואים", "ובו", "נמשחו", "כהנים", "גדולים", "ומלכים", "וכולו", "קיים", "לעתיד", "לבא"]
def ordinaryRemainder (used : Nat) := 12 - used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["אמר", "לו", "ר'", "יהודה"]) ∧
    ((context5bp1.drop 14).take 6 = ["תחלתו", "לא", "היה", "אלא", "י\"ב", "לוג"] ∧ (ordinaryRemainder 0 = 12)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (used : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["אמר", "לו", "ר'", "יהודה"]) ∧
    ((context5bp1.drop 14).take 6 = ["תחלתו", "לא", "היה", "אלא", "י\"ב", "לוג"] ∧ (0 < used → ordinaryRemainder used < 12)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold ordinaryRemainder
  omega

end Talmud.YehudaTwelveLog
