import VerifiedTalmud.Catalog
/-! 99b:1–2. The first flag says the man added something of his own worth a peruta to the loan, the second that Rabbi Meir’s view is followed. Rava says everyone agrees that betrothal with a loan alone does not take effect. Rabbi Meir holds that with a loan and a peruta her mind is on the peruta, so she is betrothed; the Rabbis hold her mind is on the loan, so she is not. -/
namespace Talmud.LoanPlusAPerutaBetrothal
open Catalog

def paragraph1 : List String := ["רבא", "אמר", "דכ\"ע", "ישנה", "לשכירות", "מתחילה", "ועד", "סוף", "ודכולי", "עלמא", "המקדש", "במלוה", "אינה", "מקודשת", "ודכולי", "עלמא", "אין", "אומן", "קונה", "בשבח", "כלי"]
def paragraph2 : List String := ["אלא", "הכא", "במאי", "עסקינן", "כגון", "שהוסיף", "לה", "נופך", "משלו", "רבי", "מאיר", "סבר", "מלוה", "ופרוטה", "דעתה", "אפרוטה", "ורבנן", "סברי", "מלוה", "ופרוטה", "דעתה", "אמלוה"]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed (addedPeruta meirView : Bool) : Bool := addedPeruta && meirView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 3 = ["רבי", "מאיר", "סבר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 4 = ["המקדש", "במלוה", "אינה", "מקודשת"]) ∧
    (betrothed false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 7 = ["רבי", "מאיר", "סבר", "מלוה", "ופרוטה", "דעתה", "אפרוטה"]) ∧
    (betrothed true true = true ∧ betrothed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoanPlusAPerutaBetrothal
