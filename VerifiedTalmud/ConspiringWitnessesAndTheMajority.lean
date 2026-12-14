import VerifiedTalmud.Catalog
/-! 11b:7–9. The first flag marks that the minority is ignored, the second that most people are healthy. Ravina derives from conspiring witnesses that one follows the majority. The flags mark that the man was already killed and that the witnesses were proven false. Then the conspiring witnesses are not executed, so examination of him cannot be the basis. -/
namespace Talmud.ConspiringWitnessesAndTheMajority
open Catalog

def paragraph7 : List String := ["רבינא", "אמר", "אתיא", "מעדים", "זוממין", "דאמר", "רחמנא", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "וגו'", "וליחוש", "דלמא", "הך", "דאסהידו", "ביה", "טרפה", "הוה", "אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא"]
def paragraph8 : List String := ["וכי", "תימא", "דבדקינן", "ליה", "והתניא", "ברבי", "אומר", "לא", "הרגו", "נהרגין", "הרגו", "אין", "נהרגין"]
def paragraph9 : List String := ["רב", "אשי", "אמר", "אתיא", "משחיטה", "עצמה", "דאמר", "רחמנא", "שחוט", "ואכול", "וליחוש", "שמא", "במקום", "נקב", "קא", "שחיט", "אלא", "לאו", "משום", "דאמרינן", "זיל", "בתר", "רובא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev followMajority (minorityIgnored majorityFit : Bool) := minorityIgnored && majorityFit
abbrev killersExecuted (killed falsified : Bool) := falsified && !killed

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 42).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 3 = ["זיל", "בתר", "רובא"]) ∧
    (followMajority true true = true ∧ followMajority false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 3 = ["הרגו", "אין", "נהרגין"]) ∧
    (killersExecuted true f = false ∧ killersExecuted false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ConspiringWitnessesAndTheMajority
