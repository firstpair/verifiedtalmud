import VerifiedTalmud.Catalog
/-! 61a:1–3, 61a:4–6, 61a:8–10, 61a:11–12, 61a:13–15, 61a:16–18. In the baraita both descriptions of interest apply to money and food. The general clause reaches objects outside those two classes as well. In Ravina’s reading the wording itself covers both terms for money and food. Compare that coverage with the general extension for other objects. Interest is agreed to even by the prohibited borrower. Robbery is compelled. In the pricing case the injured party is unaware of the discrepancy. Consent here means informed agreement. Robbery and exploitation both lack informed consent. Interest and robbery both lie outside ordinary purchase and sale. Test only the two stated objections. Interest and overcharging diverge on both objections. The passage uses wrongful taking as the common element from which robbery can be inferred. The context is that of a hired worker. Add the prohibition of robbery to the explicit wage prohibition for this case without inferring a count of punishments. -/
namespace Talmud.InterestAnalogyAndWithheldWages
open Catalog

def paragraph1 : List String := ["אם", "אינו", "ענין", "לנשך", "כסף", "שהרי", "כבר", "נאמר", "(דברים", "כג,", "כ)", "לא", "תשיך", "לאחיך", "תנהו", "ענין", "לרבית", "כסף"]
def paragraph2 : List String := ["אין", "לי", "אלא", "בלוה", "במלוה", "מנין"]
def paragraph3 : List String := ["נאמר", "נשך", "בלוה", "ונאמר", "נשך", "במלוה", "מה", "נשך", "האמור", "בלוה", "לא", "חלקת", "בו", "בין", "בכסף", "בין", "באוכל", "בין", "בנשך", "בין", "ברבית", "אף", "נשך", "האמור", "במלוה", "לא", "תחלוק", "בו", "בין", "בכסף", "בין", "באוכל", "בין", "בנשך", "בין", "ברבית", "מנין", "לרבות", "כל", "דבר", "ת\"ל", "(דברים", "כג,", "כ)", "נשך", "כל", "דבר", "אשר", "ישך"]
def paragraph4 : List String := ["רבינא", "אמר", "לא", "נשך", "באוכל", "ולא", "רבית", "בכסף", "צריכי", "קרא", "דאי", "כתיב", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ואכלך", "במרבית", "כדקאמרת", "השתא", "דכתיב", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ובמרבית", "לא", "תתן", "אכלך", "קרי", "ביה", "הכי", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ובמרבית", "ובנשך", "ובמרבית", "לא", "תתן", "אכלך"]
def paragraph5 : List String := ["והא", "תנא", "נאמר", "נאמר", "קאמר"]
def paragraph6 : List String := ["הכי", "קאמר", "אילו", "לא", "נאמר", "קרא", "הייתי", "אומר", "גזירה", "שוה", "עכשיו", "שנאמר", "קרא", "ג\"ש", "לא", "צריך", "אלא", "גזירה", "שוה", "למה", "לי", "לנשך", "כל", "דבר", "אשר", "ישך", "דלא", "כתב", "במלוה"]
def paragraph8 : List String := ["צריכי", "דאי", "כתב", "רחמנא", "לאו", "ברבית", "משום", "דחידוש", "הוא", "דאפילו", "בלוה", "אסרה", "רחמנא"]
def paragraph9 : List String := ["ואי", "כתב", "רחמנא", "לאו", "בגזל", "משום", "דבעל", "כרחיה", "אבל", "אונאה", "אימא", "לא"]
def paragraph10 : List String := ["ואי", "כתב", "רחמנא", "לאו", "באונאה", "משום", "דלא", "ידע", "דמחיל"]
def paragraph11 : List String := ["חדא", "מחדא", "לא", "אתיא", "תיתי", "חדא", "מתרתי", "הי", "תיתי", "לא", "לכתוב", "רחמנא", "לאו", "ברבית", "ותיתי", "מהנך", "מה", "להנך", "שכן", "שלא", "מדעת", "תאמר", "ברבית", "דמדעתיה"]
def paragraph12 : List String := ["לא", "לכתוב", "רחמנא", "לאו", "באונאה", "ותיתי", "מהנך", "מה", "להנך", "שכן", "אין", "דרך", "מקח", "וממכר", "בכך"]
def paragraph13 : List String := ["אלא", "לא", "לכתוב", "רחמנא", "לאו", "בגזל", "ותיתי", "מהנך", "דמאי", "פרכת", "מה", "לרבית", "שכן", "חידוש", "אונאה", "תוכיח"]
def paragraph14 : List String := ["מה", "לאונאה", "שכן", "לא", "ידע", "ומחיל", "רבית", "תוכיח"]
def paragraph15 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שכן", "גוזלו", "אף", "אני", "אביא", "גזל"]
def paragraph16 : List String := ["אמרי", "הכי", "נמי", "אלא", "לאו", "בגזל", "למה", "לי", "לכובש", "שכר", "שכיר"]
def paragraph17 : List String := ["כובש", "שכר", "שכיר", "בהדיא", "כתיב", "ביה", "(דברים", "כד,", "יד)", "לא", "תעשוק", "שכיר", "עני", "ואביון", "לעבור", "עליו", "בשני", "לאוין"]
def paragraph18 : List String := ["ולוקמה", "ברבית", "ואונאה", "ולעבור", "עליו", "בשני", "לאוין", "דבר", "הלמד", "מעניינו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context61ap7 : List String := ["אמר", "רבא", "למה", "לי", "דכתב", "רחמנא", "לאו", "ברבית", "לאו", "בגזל", "לאו", "באונאה"]
def context61ap4 : List String := ["רבינא", "אמר", "לא", "נשך", "באוכל", "ולא", "רבית", "בכסף", "צריכי", "קרא", "דאי", "כתיב", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ואכלך", "במרבית", "כדקאמרת", "השתא", "דכתיב", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ובמרבית", "לא", "תתן", "אכלך", "קרי", "ביה", "הכי", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ובמרבית", "ובנשך", "ובמרבית", "לא", "תתן", "אכלך"]
def context60bp19 : List String := ["ת\"ר", "(ויקרא", "כה,", "לז)", "את", "כספך", "לא", "תתן", "לו", "בנשך", "ובמרבית", "לא", "תתן", "אכלך", "אין", "לי", "אלא", "נשך", "בכסף", "וריבית", "באוכל", "נשך", "באוכל", "מנין", "ת\"ל", "(דברים", "כג,", "כ)", "נשך", "אוכל", "ריבית", "בכסף", "מנין", "תלמוד", "לומר", "נשך", "כסף"]
def context61bp1 : List String := ["ובעניינא", "דשכיר", "כתיב"]
inductive Wrong where
  | interest | robbery | pricing
  deriving DecidableEq
def covers (general money food : Bool) := general || money || food
def consent : Wrong → Bool := fun w => w == .interest
def sale : Wrong → Bool := fun w => w == .pricing
def compelled : Wrong → Bool := fun w => w == .robbery
def hasObjection (a b : Wrong) := (consent a == consent b) || (sale a == sale b)
def wageCount (contextual : Bool) : Nat := if contextual then 2 else 1
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context61ap7.drop 0).take 4 = ["אמר", "רבא", "למה", "לי"]) else
  if p = «ravina-(i)» then decide ((context61ap4.drop 0).take 2 = ["רבינא", "אמר"]) else
  false

theorem transfer (money food : Bool) :
    ((words.drop 14).take 4 = ["תנהו", "ענין", "לרבית", "כסף"] ∧
     (words.drop 18).take 6 = ["אין", "לי", "אלא", "בלוה", "במלוה", "מנין"] ∧
     (words.drop 60).take 4 = ["מנין", "לרבות", "כל", "דבר"]) ∧
    (((context60bp19.drop 30).take 3 = ["ריבית", "בכסף", "מנין"]) ∧ (covers true money food = true ∧ (covers false money food = false ↔ money = false ∧ food = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases money <;> cases food <;> decide

theorem ravina (cash food : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 73).take 8 = ["רבינא", "אמר", "לא", "נשך", "באוכל", "ולא", "רבית", "בכסף"] ∧
     (words.drop 121).take 5 = ["והא", "תנא", "נאמר", "נאמר", "קאמר"] ∧
     (words.drop 142).take 5 = ["אלא", "גזירה", "שוה", "למה", "לי"]) ∧
    (covers true cash food ≠ covers false cash food ↔ cash = false ∧ food = false) := by
  refine ⟨by decide, ?_⟩
  cases cash <;> cases food <;> decide

theorem specialCases  :
    (inPassage «rava» = true ∧
     (words.drop 164).take 4 = ["דאפילו", "בלוה", "אסרה", "רחמנא"] ∧
     (words.drop 173).take 3 = ["משום", "דבעל", "כרחיה"] ∧
     (words.drop 185).take 4 = ["משום", "דלא", "ידע", "דמחיל"]) ∧
    (consent .interest = true ∧ compelled .robbery = true ∧ sale .pricing = true ∧ consent .pricing = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sharedObjection  :
    (inPassage «rava» = true ∧
     (words.drop 205).take 5 = ["מה", "להנך", "שכן", "שלא", "מדעת"] ∧
     (words.drop 222).take 6 = ["שכן", "אין", "דרך", "מקח", "וממכר", "בכך"]) ∧
    (hasObjection .robbery .pricing = true ∧ hasObjection .interest .robbery = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem commonLoss  :
    (inPassage «rava» = true ∧
     (words.drop 238).take 6 = ["מה", "לרבית", "שכן", "חידוש", "אונאה", "תוכיח"] ∧
     (words.drop 244).take 8 = ["מה", "לאונאה", "שכן", "לא", "ידע", "ומחיל", "רבית", "תוכיח"] ∧
     (words.drop 264).take 5 = ["הצד", "השוה", "שבהן", "שכן", "גוזלו"]) ∧
    (hasObjection .interest .pricing = false ∧ consent .interest ≠ consent .pricing ∧ sale .interest ≠ sale .pricing) := by
  refine ⟨by decide, ?_⟩
  decide

theorem wages  :
    ((words.drop 281).take 3 = ["לכובש", "שכר", "שכיר"] ∧
     (words.drop 298).take 4 = ["לעבור", "עליו", "בשני", "לאוין"] ∧
     (words.drop 309).take 3 = ["דבר", "הלמד", "מעניינו"]) ∧
    (((context61bp1.drop 0).take 3 = ["ובעניינא", "דשכיר", "כתיב"]) ∧ (wageCount true = wageCount false + 1 ∧ wageCount true = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterestAnalogyAndWithheldWages
