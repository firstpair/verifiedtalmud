import VerifiedTalmud.Catalog
/-! 51a:12–13, 51a:14, 51a:22–23. Rabbi Shimon compares the single tenth with the lamb’s meal offering. Against the proposed bull and ram rate, this adds one log per tenth. Measure the difference before specializing to one. Against the baseline of one log, specifying any positive quantity and requiring an increase are different demands. Abaye and Rav Huna son of Rav Yehoshua differ over dividing the argument between Rabbi Shimon and Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka. On Rabba’s single-speaker reading both proposed rates exceed the ordinary amount. The renewed comparison of measures, completed on the next page, decides between them. -/
namespace Talmud.OilForOneTenthOfAnEphah
open Catalog

def paragraph12 : List String := ["או", "כלך", "לדרך", "זו", "ריבה", "כאן", "שמן", "וריבה", "במנחת", "פרים", "ואילים", "שמן", "מה", "להלן", "שני", "לוגין", "לעשרון", "אף", "כאן", "שני", "לוגין", "לעשרון"]
def paragraph13 : List String := ["נראה", "למי", "דומה", "דנין", "מנחה", "הבאה", "עשרון", "ממנחה", "הבאה", "בעשרון", "ואין", "דנין", "מנחה", "הבאה", "עשרון", "ממנחה", "הבאה", "ב'", "וג'", "עשרונים"]
def paragraph14 : List String := ["הא", "גופא", "קשיא", "אמרת", "בשמן", "להוסיף", "לה", "שמן", "והדר", "תני", "נאמר", "כאן", "שמן", "ונאמר", "במנחת", "נדבה", "שמן"]
def paragraph22 : List String := ["ודן", "דינא", "לא", "אתיא", "ליה", "ואצרכא", "בשמן", "הדר", "אמר", "תיהוי", "כמנחת", "פרים", "ואילים"]
def paragraph23 : List String := ["הדר", "אמר", "דנין"]
def context51ap10 : List String := ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "(ויקרא", "ו,", "יג)", "סלת", "מנחה", "תמיד", "הרי", "היא", "לך", "כמנחת", "תמידין", "מה", "מנחת", "תמידין", "ג'", "לוגין", "לעשרון", "אף", "זו", "ג'", "לוגין", "לעשרון"]
def context51ap11 : List String := ["ר\"ש", "אומר", "ריבה", "כאן", "שמן", "וריבה", "במנחת", "כבשים", "שמן", "מה", "להלן", "שלשת", "לוגין", "לעשרון", "אף", "כאן", "שלשת", "לוגין", "לעשרון"]
def context51ap15 : List String := ["אמר", "אביי", "מאן", "תנא", "בשמן", "להוסיף", "ר\"ש", "היא", "(ואילו", "לא", "נאמר", "קאמר)", "ובדינא", "מאן", "קא", "מהדר", "רבי", "ישמעאל"]
def context51ap16 : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "כולה", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "היא"]
def context51ap20 : List String := ["רבה", "אמר", "כולה", "ר\"ש", "[ואילו", "לא", "נאמר", "קאמר]"]
def context51ap21 : List String := ["וה\"ק", "בשמן", "להוסיף", "לה", "שמן", "דאי", "לקבוע", "לה", "שמן", "לא", "צריך", "כיון", "דכתיב", "בה", "על", "מחבת", "כמחבת", "דמיא", "ועד", "שלא", "יאמר", "בשמן", "יש", "לי", "בדין"]
def context51bp1 : List String := ["מנחה", "הבאה", "עשרון", "וכו':"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph22 ++ paragraph23

def rate (sameMeasure : Bool) : Nat := if sameMeasure then 3 else 2
def extraOil (total : Nat) := total - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((context51ap10.drop 1).take 7 = ["ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  if p = «shimon-bar-yochai» then decide ((context51ap11.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  if p = «abaye» then decide ((context51ap15.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context51ap16.drop 0).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbah-b-nachmani» then decide ((context51ap20.drop 0).take 2 = ["רבה", "אמר"]) else
  false

theorem twoRates (n : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context51ap11.drop 9).take 5 = ["מה", "להלן", "שלשת", "לוגין", "לעשרון"] ∧
     (words.drop 12).take 5 = ["מה", "להלן", "שני", "לוגין", "לעשרון"] ∧
     (words.drop 25).take 7 = ["דנין", "מנחה", "הבאה", "עשרון", "ממנחה", "הבאה", "בעשרון"]) ∧
    (n * rate true = n * rate false + n) := by
  refine ⟨by decide, ?_⟩
  simp [rate] <;> omega

theorem extra (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 14 = ["אמרת", "בשמן", "להוסיף", "לה", "שמן", "והדר", "תני", "נאמר", "כאן", "שמן", "ונאמר", "במנחת", "נדבה", "שמן"]) ∧
    (0 < n ∧ extraOil n = 0 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold extraOil
  omega

theorem successiveTests (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context51ap11.drop 9).take 5 = ["מה", "להלן", "שלשת", "לוגין", "לעשרון"] ∧
     (context51ap21.drop 11).take 7 = ["כיון", "דכתיב", "בה", "על", "מחבת", "כמחבת", "דמיא"] ∧
     (context51bp1.drop 0).take 3 = ["מנחה", "הבאה", "עשרון"] ∧
     (words.drop 64).take 8 = ["ואצרכא", "בשמן", "הדר", "אמר", "תיהוי", "כמנחת", "פרים", "ואילים"] ∧
     (words.drop 72).take 3 = ["הדר", "אמר", "דנין"]) ∧
    (0 < extraOil (rate s) ∧ (extraOil (rate s) = 2 ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OilForOneTenthOfAnEphah
