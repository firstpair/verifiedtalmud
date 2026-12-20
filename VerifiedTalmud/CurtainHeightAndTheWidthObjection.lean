import VerifiedTalmud.Catalog
/-! 2b:4–5, 2b:8, 2b:16. On the alternative vertical reading, five cubits start at the altar rim. The stated figures determine the height of that rim uniquely without fixing the entrance width. Abaye cites the baraita with Rabbi Yehuda’s express dissent. The answer lets the stated height dispute carry over to width. Either reconstruction leaves the recorded height dispute unchanged. Follow the question into the next page. In the presence of the ornament, compare an effective exception with the twenty-cubit limit attributed to the sanctuary analogy. This records the challenge before the replies. -/
namespace Talmud.CurtainHeightAndTheWidthObjection
open Catalog

def paragraph4 : List String := ["ואיבעית", "אימא", "כי", "כתיב", "קלעים", "חמש", "עשרה", "אמה", "לכתף", "בגובהה", "הוא", "דכתיב"]
def paragraph5 : List String := ["גובהה", "והא", "כתיב", "וקומה", "חמש", "אמות", "ההוא", "משפת", "מזבח", "ולמעלה"]
def paragraph8 : List String := ["וליפלוג", "במתני'", "פליג", "בגובהה", "וה\"ה", "לרחבה"]
def paragraph16 : List String := ["אלא", "מעתה"]
def context2bp7 : List String := ["אמר", "אביי", "פליג", "בברייתא", "דתניא", "והרחב", "מי'", "אמות", "ימעט", "ר'", "יהודה", "אומר", "אינו", "צריך", "למעט"]
def context2bp15 : List String := ["מידי", "הוא", "טעמא", "אלא", "לרב", "הא", "מתני", "ליה", "רב", "יהודה", "לחייא", "בר", "רב", "קמיה", "דרב", "אינו", "צריך", "למעט", "וא\"ל", "אתנייה", "צריך", "למעט"]
def context3ap1 : List String := ["לא", "תיהני", "ליה", "אמלתרא", "דהא", "היכל", "אמלתרא", "הויא", "ליה", "ואפי'", "הכי", "עשרים", "אמה", "הוא", "דגבוה", "דתנן", "חמש", "אמלתראות", "של", "מילה", "היו", "על", "גביו", "זו", "למעלה", "מזו", "וזו", "למעלה", "מזו"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph8 ++ paragraph16

def recorded (explicitHeight implicitWidth : Bool) := (explicitHeight,explicitHeight && implicitWidth)
def limitTest (height : Nat) (cornice relax : Bool) := height ≤ 20 ∨ (cornice && relax) = true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context2bp7.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context2bp7.drop 10).take 5 = ["יהודה", "אומר", "אינו", "צריך", "למעט"]) else
  if p = «rav» then decide ((context2bp15.drop 3).take 2 = ["אלא", "לרב"]) else
  false

theorem datum (rim : Nat) :
    ((words.drop 4).take 8 = ["קלעים", "חמש", "עשרה", "אמה", "לכתף", "בגובהה", "הוא", "דכתיב"] ∧
     (words.drop 19).take 3 = ["משפת", "מזבח", "ולמעלה"]) ∧
    (rim + 5 = 15 ↔ rim = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem implicit (x : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 4 = ["פליג", "בגובהה", "וה\"ה", "לרחבה"]) ∧
    ((recorded true x).1 = true ∧ ((recorded true x).2 = true ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem cornice (h : Nat) :
    (inPassage «rav» = true ∧
     (context3ap1.drop 0).take 4 = ["לא", "תיהני", "ליה", "אמלתרא"] ∧
     (context3ap1.drop 11).take 4 = ["עשרים", "אמה", "הוא", "דגבוה"] ∧
     (words.drop 28).take 2 = ["אלא", "מעתה"]) ∧
    ((limitTest h true true ∧ ¬limitTest h true false) ↔ 20 < h) := by
  refine ⟨by decide, ?_⟩
  simp [limitTest]

end Talmud.CurtainHeightAndTheWidthObjection
