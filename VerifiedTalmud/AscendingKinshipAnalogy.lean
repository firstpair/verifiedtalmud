import VerifiedTalmud.Catalog
/-! 75b:3–4, 75b:5. Place the wife at zero and count older generations positively. A grandmother is above the mother on this scale. Rav Ashi later reads the original direction by severity instead. For the ascending side of the comparison, direct mention stops at the first step. Abaye compares the full three-generation spans, including the focal woman, to reach the second step. -/
namespace Talmud.AscendingKinshipAnalogy
open Catalog

def paragraph3 : List String := ["אמר", "מר", "מנין", "לעשות", "למטה", "כלמעלה", "מאי", "למטה", "כלמעלה", "אילימא", "בת", "בנה", "ובת", "בתה", "כבתה", "בהדי", "הדדי", "קאתיין"]
def paragraph4 : List String := ["אלא", "אם", "חמיו", "ואם", "חמותו", "כחמותו", "האי", "למטה", "כלמעלה", "למעלה", "כלמטה", "הואי", "תני", "למעלה", "כלמטה"]
def paragraph5 : List String := ["אי", "הכי", "נאמר", "כאן", "זמה", "ונאמר", "להלן", "זמה", "ומה", "השתא", "אינהי", "לא", "כתיבה", "זמה", "דידהו", "כתיבא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def context75bp6 : List String := ["אמר", "אביי", "הכי", "קאמר", "מנין", "לעשות", "שלשה", "דורות", "למעלה", "כשלשה", "דורות", "למטה", "נאמר", "למטה", "זמה", "ונאמר", "למעלה", "זמה", "מה", "למטה", "שלשה", "דורות", "אף", "למעלה", "שלשה", "דורות"]
def context75bp8 : List String := ["רב", "אשי", "אמר", "לעולם", "כדקתני", "ומאי", "למטה", "למטה", "באיסור"]
def aboveByGeneration (level : Int) := decide (0 < level)
def named (upstairs : Bool) (distance : Nat) := !upstairs || decide (distance ≤ 1)
def reached (span distance : Nat) := decide (distance ≤ span)
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context75bp6.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-ashi» then decide ((context75bp8.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem direction  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["בת", "בנה", "ובת", "בתה", "כבתה"] ∧
     (words.drop 30).take 3 = ["תני", "למעלה", "כלמטה"]) ∧
    (aboveByGeneration 2 ≠ aboveByGeneration (-2) ∧ aboveByGeneration 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem noExplicitGrandmother  :
    (inPassage «abaye» = true ∧
     (words.drop 43).take 6 = ["אינהי", "לא", "כתיבה", "זמה", "דידהו", "כתיבא"]) ∧
    (((context75bp6.drop 18).take 8 = ["מה", "למטה", "שלשה", "דורות", "אף", "למעלה", "שלשה", "דורות"]) ∧ (named true 2 = false ∧ reached 2 2 = true ∧ reached 2 3 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AscendingKinshipAnalogy
