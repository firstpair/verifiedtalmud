import VerifiedTalmud.Catalog
/-! 9a:1–3, 9a:4–7, 9a:8–9, 9a:10–12, 9a:16. Rabbi Yehuda accepts pulling the camel and leading the donkey. The proposed rival reading also accepts one reversed pairing. The list can highlight that difference without deciding whether riding alone works. The two reports disagree over which reverse pairing works. In each, exactly one of pulling a donkey and leading a camel succeeds. Neither succeeds on the stricter test. The rider could guide with his feet. Once that act is present, guidance suffices even without using the hand. This reopens how to apportion the rein. For a rein measured in equal segments allocate the grasped part to the holder and the rest to the rider. The sum balances, but lifting for oneself alone fails the proposed requirement of intention for another. This is the objection to the division. On the answer to Rabbi Eliezer’s formulation take the rider to guide by foot and the other person to lead by hand. The acts differ while passing the same guidance test. -/
namespace Talmud.PullingLeadingAndTheRein
open Catalog

def paragraph1 : List String := ["במדה", "זאת", "קנו", "ר'", "יהודה", "אומר", "לעולם", "לא", "קנה", "עד", "שתהא", "משיכה", "בגמל", "והנהגה", "בחמור"]
def paragraph2 : List String := ["קתני", "מיהת", "או", "שהיה", "אחד", "מושך", "ואחד", "מנהיג", "מושך", "ומנהיג", "אין", "אבל", "רכוב", "לא"]
def paragraph3 : List String := ["הוא", "הדין", "דאפילו", "רכוב", "והא", "דקתני", "מושך", "ומנהיג", "לאפוקי", "מדר'", "יהודה", "דאמר", "עד", "שתהא", "משיכה", "בגמל", "והנהגה", "בחמור", "קמשמע", "לן", "דאפילו", "איפכא", "נמי", "קני"]
def paragraph4 : List String := ["אי", "הכי", "ליערבינהו", "וליתנינהו", "שנים", "שהיו", "מושכין", "ומנהיגין", "בין", "בגמל", "בין", "בחמור"]
def paragraph5 : List String := ["איכא", "חד", "צד", "דלא", "קני", "איכא", "דאמרי", "משיכה", "בחמור", "ואיכא", "דאמרי", "הנהגה", "בגמל"]
def paragraph6 : List String := ["ואית", "דמותיב", "מסיפא", "במדה", "זו", "קנה", "במדה", "זו", "למעוטי", "מאי", "לאו", "למעוטי", "רכוב", "לא", "למעוטי", "איפכא"]
def paragraph7 : List String := ["אי", "הכי", "היינו", "ר'", "יהודה", "איכא", "בינייהו", "צד", "אחד", "דלא", "קנה", "אית", "דאמרי", "משיכה", "בחמור", "ואיכא", "דאמרי", "הנהגה", "בגמל"]
def paragraph8 : List String := ["ת\"ש", "אחד", "רכוב", "חמור", "ואחד", "תפוס", "במוסירה", "זה", "קנה", "חמור", "וזה", "קנה", "מוסירה", "שמע", "מינה", "רכוב", "קני"]
def paragraph9 : List String := ["הכא", "נמי", "במנהיג", "ברגליו", "אי", "הכי", "נקני", "נמי", "רכוב", "במוסירה", "אימא", "זה", "קנה", "חמור", "וחצי", "מוסירה", "וזה", "קנה", "חצי", "מוסירה"]
def paragraph10 : List String := ["בשלמא", "רכוב", "קני", "דקמגבה", "ליה", "בן", "דעת", "אלא", "תפוס", "במוסירה", "במאי", "קני"]
def paragraph11 : List String := ["אימא", "זה", "קנה", "חמור", "וכוליה", "מוסירה", "וזה", "קני", "מה", "שתפוס", "בידו"]
def paragraph12 : List String := ["האי", "מאי", "אם", "תימצי", "לומר", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו", "הני", "מילי", "היכא", "דקא", "מגבה", "ליה", "אדעתא", "דחבריה", "האי", "אדעתא", "דידיה", "קא", "מגבה", "ליה", "איהו", "לא", "קני", "לאחריני", "מקני"]
def paragraph16 : List String := ["ת\"ש", "ר'", "אליעזר", "אומר", "רכוב", "בשדה", "ומנהיג", "בעיר", "קנה", "הכא", "נמי", "מנהיג", "ברגליו", "אי", "הכי", "היינו", "מנהיג", "תרי", "גווני", "מנהיג"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph16
def context8bp13 : List String := ["ת\"ש", "שנים", "שהיו", "מושכין", "בגמל", "ומנהיגין", "בחמור", "או", "שהיה", "אחד", "מושך", "ואחד", "מנהיג"]
def customary (camel pull : Bool) := camel == pull
def expanded (alsoPullDonkey camel pull : Bool) :=
  customary camel pull || pull == alsoPullDonkey
def share (length grasp : Nat) := (length - grasp, min length grasp)
def acquiresForOther (intent eligible : Bool) := intent && eligible
def guided (byHand byFoot : Bool) := byHand || byFoot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 203).take 3 = ["ר'", "אליעזר", "אומר"]) else
  false

theorem custom (c p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["עד", "שתהא", "משיכה", "בגמל", "והנהגה", "בחמור"] ∧
     (words.drop 23).take 6 = ["מושך", "ומנהיג", "אין", "אבל", "רכוב", "לא"] ∧
     (words.drop 37).take 3 = ["לאפוקי", "מדר'", "יהודה"]) ∧
    (((context8bp13.drop 1).take 6 = ["שנים", "שהיו", "מושכין", "בגמל", "ומנהיגין", "בחמור"]) ∧ (customary c p = true ↔ c = p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem reversals (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 2 = ["ליערבינהו", "וליתנינהו"] ∧
     (words.drop 65).take 5 = ["איכא", "חד", "צד", "דלא", "קני"] ∧
     (words.drop 91).take 3 = ["לא", "למעוטי", "איפכא"] ∧
     (words.drop 94).take 5 = ["אי", "הכי", "היינו", "ר'", "יהודה"]) ∧
    (expanded a false true ≠ expanded a true false ∧ customary false true = false ∧ customary true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem rider (h : Bool) :
    ((words.drop 114).take 6 = ["אחד", "רכוב", "חמור", "ואחד", "תפוס", "במוסירה"] ∧
     (words.drop 132).take 2 = ["במנהיג", "ברגליו"] ∧
     (words.drop 144).take 2 = ["וחצי", "מוסירה"]) ∧
    (guided h true = true ∧ guided false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem rein (g n : Nat) :
    ((words.drop 158).take 4 = ["תפוס", "במוסירה", "במאי", "קני"] ∧
     (words.drop 170).take 3 = ["מה", "שתפוס", "בידו"] ∧
     (words.drop 191).take 6 = ["האי", "אדעתא", "דידיה", "קא", "מגבה", "ליה"]) ∧
    (g ≤ n → (share n g).1 + (share n g).2 = n ∧ acquiresForOther false true = false) := by
  refine ⟨by decide, ?_⟩
  simp [share, acquiresForOther]

theorem twoModes  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 203).take 8 = ["ר'", "אליעזר", "אומר", "רכוב", "בשדה", "ומנהיג", "בעיר", "קנה"] ∧
     (words.drop 219).take 3 = ["תרי", "גווני", "מנהיג"]) ∧
    (guided false true = guided true false ∧ guided false true = true ∧ (false,true) ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PullingLeadingAndTheRein
