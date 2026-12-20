import VerifiedTalmud.Catalog
/-! 84a:6–7, 84a:13, 84a:14. Rami bar Ḥama proposes an offering from last year. Under Rav Ḥisda’s demand for fresh ears when offered, that candidate and cancellation both fail, for different reasons. In Rabbi Akiva’s argument the two loaves must be the first wheat. Count any prior wheat offerings, then insert one wheat omer. The stated objection concerns Rabbi Yoḥanan’s proposed ground, without denying the barley rule. Take the exclusions in the continuation on 84b as restrictions on bringing first fruits. Do not transfer the ruling on the omer to all fruit or infer the effect after bringing. -/
namespace Talmud.FreshnessAndFirstWheat
open Catalog

def paragraph6 : List String := ["אמר", "ליה", "רחמנא", "אמר", "לך", "(ויקרא", "כג,", "יד)", "לדורותיכם", "ואת", "אמרת", "תיבטל"]
def paragraph7 : List String := ["אמר", "ליה", "ומי", "קאמינא", "אנא", "תיבטל", "לייתי", "מדאשתקד", "בעינא", "כרמל", "וליכא"]
def paragraph13 : List String := ["דבר", "אחר", "אם", "אתה", "אומר", "עומר", "בא", "מן", "החיטין", "אין", "שתי", "הלחם", "ביכורים", "אלמא", "משום", "ביכורים", "הוא", "תיובתא"]
def paragraph14 : List String := ["תנן", "התם", "אין", "מביאין", "ביכורים", "חוץ", "משבעת", "המינין", "ולא"]
def context84ap5 : List String := ["רמי", "ליה", "רמי", "בר", "חמא", "לרב", "חסדא", "תנן", "שומרי", "ספיחין", "בשביעית", "נוטלין", "שכרן", "מתרומת", "הלשכה", "ורמינהו", "(ויקרא", "כה,", "ו)", "לאכלה", "ולא", "לשריפה"]
def context84ap8 : List String := ["ולייתי", "מכרמל", "דאשתקד", "אמר", "קרא", "(ויקרא", "ב,", "יד)", "כרמל", "תקריב", "בעינא", "כרמל", "בשעת", "הקרבה", "וליכא"]
def context84ap12 : List String := ["רבי", "עקיבא", "אומר", "מצינו", "יחיד", "שמביא", "חובתו", "מן", "החיטין", "ומביא", "חובתו", "מן", "השעורין", "ואף", "ציבור", "מביא", "חובתו", "מן", "החיטין", "ומביא", "חובתו", "מן", "השעורין", "אם", "אתה", "אומר", "מן", "החיטין", "לא", "מצינו", "ציבור", "שמביא", "חובתו", "מן", "השעורין"]
def context84ap10 : List String := ["מותיב", "רבה", "(ויקרא", "ב,", "יד)", "ואם", "תקריב", "מנחת", "בכורים", "במנחת", "העומר", "הכתוב", "מדבר", "מהיכן", "היא", "באה", "מן", "השעורים", "אתה", "אומר", "מן", "השעורים", "או", "אינו", "אלא", "מן", "החיטין"]
def context84ap9 : List String := ["איתמר", "רבי", "יוחנן", "אמר", "כרמל", "תקריב", "ר'", "אלעזר", "אומר", "ראשית", "קצירך", "ראשית", "קצירך", "ולא", "סוף", "קצירך"]
def context84bp1 : List String := ["מתמרים", "שבהרים", "ולא", "מפירות", "שבעמקים", "אמר", "עולא", "אם", "הביא", "לא", "קידש"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph13 ++ paragraph14

def satisfies (brought freshNow : Bool) := brought && freshNow
def eligible (listed mountainDate valleyFruit : Bool) :=
  listed && !mountainDate && !valleyFruit

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context84ap5.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((context84ap5.drop 5).take 2 = ["לרב", "חסדא"]) else
  if p = «rabbi-akiva» then decide ((context84ap12.drop 0).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabbah-b-nachmani» then decide ((context84ap10.drop 0).take 2 = ["מותיב", "רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context84ap9.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem storedCrop (f : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (context84ap8.drop 10).take 4 = ["בעינא", "כרמל", "בשעת", "הקרבה"] ∧
     (words.drop 8).take 4 = ["לדורותיכם", "ואת", "אמרת", "תיבטל"] ∧
     (words.drop 18).take 5 = ["לייתי", "מדאשתקד", "בעינא", "כרמל", "וליכא"]) ∧
    (satisfies true false = satisfies false f ∧ satisfies true true ≠ satisfies true false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem wheat (previous : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 11 = ["אם", "אתה", "אומר", "עומר", "בא", "מן", "החיטין", "אין", "שתי", "הלחם", "ביכורים"]) ∧
    (previous + 1 ≠ 0 ∧ (previous + 1 = 1 ↔ previous = 0)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem species (d v : Bool) :
    ((context84bp1.drop 0).take 5 = ["מתמרים", "שבהרים", "ולא", "מפירות", "שבעמקים"] ∧
     (words.drop 43).take 7 = ["אין", "מביאין", "ביכורים", "חוץ", "משבעת", "המינין", "ולא"]) ∧
    (eligible true d v = false ↔ d = true ∨ v = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases v <;> decide

end Talmud.FreshnessAndFirstWheat
