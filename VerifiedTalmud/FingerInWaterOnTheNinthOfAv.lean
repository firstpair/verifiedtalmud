import VerifiedTalmud.Catalog
/-! 54b:14–15. Putting even a finger into water on the Ninth of Av, as on Yom Kippur. The flags are the two days. The only stated difference is labour: forbidden on a communal fast, on the Ninth of Av only where the custom forbids it. The flags are a communal fast and such a custom. -/
namespace Talmud.FingerInWaterOnTheNinthOfAv
open Catalog

def paragraph14 : List String := ["מסייע", "לרבי", "אלעזר", "דא\"ר", "אלעזר", "אסור", "לו", "לאדם", "שיושיט", "אצבעו", "במים", "בתשעה", "באב", "כדרך", "שאסור", "להושיט", "אצבעו", "ביום", "הכיפורים"]
def paragraph15 : List String := ["מיתיבי", "אין", "בין", "תשעה", "באב", "לתענית", "ציבור", "אלא", "שזה", "אסור", "בעשיית", "מלאכה", "וזה", "מותר", "בעשיית", "מלאכה", "במקום", "שנהגו", "הא", "לכל", "דבריהם", "זה", "וזה", "שוין", "ואילו", "גבי", "תענית", "ציבור", "תניא", "כשאמרו", "אסור", "ברחיצה", "לא", "אמרו", "אלא", "כל", "גופו", "אבל", "פניו", "ידיו", "ורגליו", "לא"]

def words : List String := paragraph14 ++ paragraph15
abbrev washingForbidden (ninthOfAv yomKippur : Bool) : Bool := ninthOfAv || yomKippur
abbrev laborForbidden (communalFast customForbids : Bool) : Bool := communalFast || customForbids

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 3 = ["אלעזר", "אסור", "לו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 8 = ["אסור", "לו", "לאדם", "שיושיט", "אצבעו", "במים", "בתשעה", "באב"]) ∧
    (washingForbidden true false = true ∧ washingForbidden false true = true ∧ washingForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 11 = ["אין", "בין", "תשעה", "באב", "לתענית", "ציבור", "אלא", "שזה", "אסור", "בעשיית", "מלאכה"]) ∧
    (laborForbidden true c = true ∧ laborForbidden false true = true ∧ laborForbidden false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FingerInWaterOnTheNinthOfAv
