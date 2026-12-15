import VerifiedTalmud.Catalog
/-! 8a:15–17. The first flag marks leaven under rubble, the second rubble a dog can dig through. Rubble too deep for a dog counts as removal; here a dog can reach it, so it needs a search. The first flag marks one on a mitzva, the second a search for his own lost item. Rav Ashi answers that he might lose a needle and look for it, which is no longer a mitzva. -/
namespace Talmud.DogsAndTheNeedleInTheHole
open Catalog

def paragraph15 : List String := ["תנא", "אין", "מחייבין", "אותו", "להכניס", "ידו", "לחורין", "ולסדקין", "לבדוק", "מפני", "הסכנה", "מאי", "סכנה", "אי", "נימא", "מפני", "סכנת", "עקרב", "כי", "משתמש", "היכי", "אישתמש", "לא", "צריכא", "דנפל"]
def paragraph16 : List String := ["אי", "נפל", "למה", "לי", "בדיקה", "והתנן", "חמץ", "שנפלה", "עליו", "מפולת", "הרי", "הוא", "כמבוער", "התם", "שאין", "הכלב", "יכול", "לחפש", "אחריו", "הכא", "כשהכלב", "יכול", "לחפש", "אחריו"]
def paragraph17 : List String := ["והא", "אמר", "ר'", "אלעזר", "שלוחי", "מצוה", "אינן", "ניזוקין", "אמר", "רב", "אשי", "שמא", "תאבד", "לו", "מחט", "ואתי", "לעיוני", "בתרה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev needsSearch (underRubble dogCanReach : Bool) : Bool := !underRubble || dogCanReach
abbrev protectedAgent (onMitzva searchingLoss : Bool) : Bool := onMitzva && !searchingLoss

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 50).take 3 = ["אמר", "ר'", "אלעזר"]) else
  if p = «rav-ashi» then decide ((words.drop 57).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 44).take 5 = ["הכא", "כשהכלב", "יכול", "לחפש", "אחריו"]) ∧
    (needsSearch true false = false ∧ needsSearch true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 60).take 7 = ["שמא", "תאבד", "לו", "מחט", "ואתי", "לעיוני", "בתרה"]) ∧
    (protectedAgent true false = true ∧ protectedAgent true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DogsAndTheNeedleInTheHole
