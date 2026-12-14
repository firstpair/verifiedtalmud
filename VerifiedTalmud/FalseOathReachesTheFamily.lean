import VerifiedTalmud.Catalog
/-! 39a:18–20. The first flag marks a false oath and the second a relative of the sinner. For other transgressions punishment reaches only the sinner; for a false oath it reaches his family too. The first flag marks the sinner himself and the second membership in his family. Rabbi reads the verse to limit excision to the sinner; the family is not cut off. -/
namespace Talmud.FalseOathReachesTheFamily
open Catalog

def paragraph18 : List String := ["כל", "עבירות", "שבתורה", "נפרעין", "ממנו", "וכאן", "ממנו", "וממשפחתו", "וכל", "עבירות", "שבתורה", "ממשפחתו", "לא"]
def paragraph19 : List String := ["והכתיב", "(ויקרא", "כ,", "ה)", "ושמתי", "אני", "את", "פני", "באיש", "ההוא", "ובמשפחתו", "ותניא", "אמר", "ר\"ש", "אם", "הוא", "חטא", "משפחתו", "מה", "חטאת", "לומר", "לך", "אין", "לך", "משפחה", "שיש", "בה", "מוכס", "שאין", "כולה", "מוכסין", "ושיש", "בה", "לסטים", "שאין", "כולה", "לסטים", "מפני", "שמחפין", "עליו"]
def paragraph20 : List String := ["התם", "בדינא", "אחרינא", "הכא", "בדינא", "דידיה", "כדתניא", "רבי", "אומר", "והכרתי", "אותו", "מה", "ת\"ל", "לפי", "שנאמר", "ושמתי", "אני", "את", "פני", "יכול", "כל", "המשפחה", "כולה", "בהיכרת", "ת\"ל", "אותו", "אותו", "בהיכרת", "ולא", "כל", "המשפחה", "כולה", "בהיכרת"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev punishedRelative (falseOath relative : Bool) := !relative || falseOath
abbrev cutOff (sinner inFamily : Bool) := sinner

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 60).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 3 = ["וכאן", "ממנו", "וממשפחתו"]) ∧
    (punishedRelative o false = true ∧ punishedRelative o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 79).take 7 = ["אותו", "בהיכרת", "ולא", "כל", "המשפחה", "כולה", "בהיכרת"]) ∧
    (cutOff false f = false ∧ cutOff true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FalseOathReachesTheFamily
