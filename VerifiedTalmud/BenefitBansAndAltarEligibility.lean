import VerifiedTalmud.Catalog
/-! 28a:10–19. Fix mixtures meeting the respective conditions of the two lists. Each reason, a prohibition of benefit in ordinary use or unfitness for the altar, leaves room for the opposite prediction in the other setting. The flags represent the two independent teachings. A blemish already excludes. Plowing with unlike animals refutes exclusion for every offense. Restrict the narrower inference to the capital class established by two witnesses. In the remaining case of a single witness or owner’s report, the next lines introduce Rabbi Shimon’s further argument and the textual exclusion. -/
namespace Talmud.BenefitBansAndAltarEligibility
open Catalog

def paragraph10 : List String := ["ובחולין", "נמי", "תנינא", "ואלו", "אסורין", "ואוסרין", "בכל", "שהן", "יין", "נסך", "ועבודת", "כוכבים", "וציפרי", "מצורע", "ועורות", "לבובין"]
def paragraph11 : List String := ["ושיער", "נזיר", "ופטר", "חמור", "ובשר", "בחלב", "ושור", "הנסקל", "ועגלה", "ערופה", "וחולין", "שנשחטו", "בעזרה", "[ושעיר", "המשתלח]", "הרי", "אלו", "אסורין", "ואוסרין", "בכל", "שהן"]
def paragraph12 : List String := ["צריכי", "דאי", "אשמעינן", "התם", "(דאיסורי", "הנאה", "דלא", "בטלי", "אבל", "הכא", "ליבטלי)"]
def paragraph13 : List String := ["ואי", "אשמועינן", "הכא", "דלגבוה", "דמאיס", "אבל", "להדיוט", "אימא", "איסורי", "הנאה", "ליבטלו", "ברובא", "קמ\"ל"]
def paragraph14 : List String := ["ורובע", "ונרבע", "מנלן", "דאסירי", "לגבוה", "דתנו", "רבנן", "(ויקרא", "א,", "ב)", "מן", "הבהמה", "להוציא", "רובע", "ונרבע"]
def paragraph15 : List String := ["והלא", "דין", "הוא", "ומה", "בעל", "מום", "שלא", "נתעבדה", "בה", "עבירה", "פסול", "לגבי", "מזבח", "רובע", "ונרבע", "שנעבדה", "בהן", "עבירה", "אינו", "דין", "שאסורין", "לגבי", "מזבח"]
def paragraph16 : List String := ["חורש", "בשור", "וחמור", "יוכיח", "שנתעבדה", "בו", "עבירה", "ומותר", "לגבי", "מזבח"]
def paragraph17 : List String := ["מה", "לחורש", "בשור", "וחמור", "שאין", "חייבין", "מיתה", "תאמר", "ברובע", "ונרבע", "שחייבין", "מיתה"]
def paragraph18 : List String := ["טול", "לך", "מה", "שהבאתה", "הרי", "שנתעבדה", "בהן", "עבירה", "בשני", "עדים"]
def paragraph19 : List String := ["נעבדה", "בהן", "עבירה", "על", "פי", "עד", "אחד", "או", "על", "פי", "הבעלים", "מנין"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def context28ap20 : List String := ["אמר", "רבי", "שמעון", "אני", "דן", "ומה", "בעל", "מום", "שאין", "התראת", "שני", "עדים", "פוסלתו", "מאכילה", "הודאת", "עד", "אחד", "פוסלתו", "מהקרבה", "ברובע", "ונרבע", "שהודאת", "שני", "עדים", "פוסלתו", "מאכילה", "אינו", "דין", "שהודאת", "עד", "אחד", "פוסלתו", "מהקרבה"]
def context28ap21 : List String := ["ת\"ל", "מן", "הבהמה", "להוציא", "רובע", "ונרבע", "והא", "אתיא", "מדינא", "(לא", "אתיא)"]
inductive Ground where
  | blemish | plowing | capitalAct
  deriving DecidableEq
def nonVoid (benefit altar forAltar : Bool) := if forAltar then altar else benefit
def narrow (x : Ground) (two : Bool) := x == .blemish || (x == .capitalAct && two)
def expanded (x : Ground) := x != .plowing
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context28ap20.drop 0).take 5 = ["אמר", "רבי", "שמעון", "אני", "דן"]) else
  false

theorem textualCase (a b : Bool) :
    ((words.drop 3).take 5 = ["ואלו", "אסורין", "ואוסרין", "בכל", "שהן"] ∧
     (words.drop 31).take 6 = ["הרי", "אלו", "אסורין", "ואוסרין", "בכל", "שהן"] ∧
     (words.drop 37).take 1 = ["צריכי"] ∧
     (words.drop 51).take 9 = ["דלגבוה", "דמאיס", "אבל", "להדיוט", "אימא", "איסורי", "הנאה", "ליבטלו", "ברובא"]) ∧
    ((nonVoid b a true = true ∧ nonVoid b a false = true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (x : Ground) (two : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 71).take 5 = ["מן", "הבהמה", "להוציא", "רובע", "ונרבע"] ∧
     (words.drop 80).take 6 = ["בעל", "מום", "שלא", "נתעבדה", "בה", "עבירה"] ∧
     (words.drop 99).take 4 = ["חורש", "בשור", "וחמור", "יוכיח"] ∧
     (words.drop 113).take 3 = ["שאין", "חייבין", "מיתה"] ∧
     (words.drop 129).take 2 = ["בשני", "עדים"] ∧
     (words.drop 134).take 9 = ["על", "פי", "עד", "אחד", "או", "על", "פי", "הבעלים", "מנין"]) ∧
    (((context28ap20.drop 26).take 7 = ["אינו", "דין", "שהודאת", "עד", "אחד", "פוסלתו", "מהקרבה"] ∧ (context28ap21.drop 0).take 6 = ["ת\"ל", "מן", "הבהמה", "להוציא", "רובע", "ונרבע"]) ∧ (narrow x two ≠ expanded x ↔ x = .capitalAct ∧ two = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> cases two <;> decide

end Talmud.BenefitBansAndAltarEligibility
