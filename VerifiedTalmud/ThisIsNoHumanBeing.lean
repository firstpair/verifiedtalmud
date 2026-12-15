import VerifiedTalmud.Catalog
/-! 10b:5–6. He said he was not a human being but like an angel, so the rule that no man be present did not apply. The first flag is that the person present counts as an ordinary human; the second that Antoninus allowed him. One does not report distressing news, and leaving would slight the king; so he prayed and revived him. The first flag is reporting the death; the second leaving the slave. -/
namespace Talmud.ThisIsNoHumanBeing
open Catalog

def paragraph5 : List String := ["יומא", "חד", "אשכחיה", "לר'", "חנינא", "בר", "חמא", "דהוה", "יתיב", "אמר", "לא", "אמינא", "לך", "בעידנא", "דאתינא", "לא", "נשכח", "גבר", "קמך", "א\"ל", "לית", "דין", "בר", "איניש", "א\"ל", "אימא", "ליה", "לההוא", "עבדא", "דגני", "אבבא", "דקאים", "וליתי"]
def paragraph6 : List String := ["אזל", "ר'", "חנינא", "בר", "חמא", "אשכחיה", "דהוה", "קטיל", "אמר", "היכי", "אעביד", "אי", "איזיל", "ואימא", "ליה", "דקטיל", "אין", "משיבין", "על", "הקלקלה", "אשבקיה", "ואיזיל", "קא", "מזלזלינן", "במלכותא", "בעא", "רחמי", "עליה", "ואחייה", "ושדריה", "אמר", "ידענא", "זוטי", "דאית", "בכו", "מחיה", "מתים", "מיהו", "בעידנא", "דאתינא", "לא", "נשכח", "איניש", "קמך"]

def words : List String := paragraph5 ++ paragraph6
abbrev allowedPresent (human invited : Bool) : Bool := !human || invited
abbrev chosenCourse (reportDeath leaveIt : Bool) : Bool := !reportDeath && !leaveIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 4).take 3 = ["חנינא", "בר", "חמא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 4 = ["לית", "דין", "בר", "איניש"]) ∧
    (allowedPresent false i = true ∧ allowedPresent true false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r l : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 49).take 4 = ["אין", "משיבין", "על", "הקלקלה"]) ∧
    (chosenCourse false false = true ∧ chosenCourse true l = false ∧ chosenCourse r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases l <;> decide

end Talmud.ThisIsNoHumanBeing
