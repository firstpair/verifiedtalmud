import VerifiedTalmud.Catalog
/-! 109a:1–3. Compare two possible readings of an ambiguous deed at enforcement. Only a lower bound met by both is guaranteed. The challenge imports Rabba bar Avuh’s best-item reading from 108b:23. Ulla’s report at 108b:24 can allow the inferior loft. Compare what the better house alone would cover with what either reading guarantees. -/
namespace Talmud.ThePurchaserAndTheInferiorLoft
open Catalog

def paragraph1 : List String := ["ואמאי", "ליחזי", "היידן", "נפל", "היידן", "מת"]
def paragraph2 : List String := ["לוקח", "קא", "אמרת", "שאני", "לוקח", "דיד", "בעל", "השטר", "על", "התחתונה"]
def paragraph3 : List String := ["השתא", "דאתית", "להכי", "אפילו", "תימא", "עלייה", "דגריעה", "יד", "בעל", "השטר", "על", "התחתונה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context108bp23 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "דאמר", "אחד", "משוורי", "הקדש", "אבל", "אמר", "שור", "בשוורי", "הקדש", "הגדול", "שבהן", "הקדש", "תורא", "בתוראי", "קאמר"]
def context108bp24 : List String := ["איני", "והאמר", "רב", "הונא", "אמר", "ר'", "חייא", "משמיה", "דעולא", "האומר", "לחבירו", "בית", "בביתי", "אני", "מוכר", "לך", "מראהו", "עלייה", "לאו", "משום", "דגריע", "לא", "מעולה", "שבבתים:"]
abbrev claim2010 (low high demand : Nat) := demand ≤ low ∧ demand ≤ high
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((context108bp23.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «ulla» then decide ((context108bp24.drop 8).take 1 = ["דעולא"]) else
  false

theorem textualCase (l h : Nat) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 0).take 6 = ["ואמאי", "ליחזי", "היידן", "נפל", "היידן", "מת"] ∧
     (words.drop 11).take 5 = ["דיד", "בעל", "השטר", "על", "התחתונה"]) ∧
    (l ≤ h → (claim2010 l h h ↔ l = h)) := by
  refine ⟨by decide, ?_⟩
  unfold claim2010
  omega

theorem consequence (l h d : Nat) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 19).take 9 = ["אפילו", "תימא", "עלייה", "דגריעה", "יד", "בעל", "השטר", "על", "התחתונה:"]) ∧
    ((d ≤ h ∧ ¬ claim2010 l h d) ↔ l < d ∧ d ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold claim2010
  omega

end Talmud.ThePurchaserAndTheInferiorLoft
