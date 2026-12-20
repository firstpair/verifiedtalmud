import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37b:10, 37b:26. For Rabbi Eliezer ben Yaakov’s statement, isolate a concealed decision at the time of marriage while the other party relies on continuity. The model makes no inference from a later change of mind. In the comparison with Rabbi Yirmeya, distinguish certainty that one current owner holds the path from an inheritance claim that fails on one account of descent. Rabbi Abba’s reply permits accepting Admon’s result in the first case while preserving the prior decision in the second. -/
namespace Talmud.ConcealedIntentionAndTheLostPath
open Catalog

def paragraph10 : List String := ["תנא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "לא", "ישא", "אדם", "אשתו", "ודעתו", "לגרשה", "משום", "שנאמר", "(משלי", "ג,", "כט)", "אל", "תחרש", "על", "רעך", "רעה", "והוא", "יושב", "לבטח", "אתך:"]
def paragraph26 : List String := ["לימא", "ר'", "אבא", "דאמר", "כרבנן"]
def context37bp21 : List String := ["ר'", "אבא", "אמר", "רב", "קם", "דינא", "ר'", "ירמיה", "אמר", "הדר", "דינא"]
def context37bp25 : List String := ["כי", "פליגי", "בחד", "דאתי", "מכח", "ארבעה", "אדמון", "סבר", "מצי", "א\"ל", "מכל", "מקום", "דרכי", "גבך", "הוא", "ורבנן", "סברי", "דא\"ל", "אי", "שתקת", "שתקת", "ואי", "לא", "מהדרנא", "שטרא", "למרייהו", "ולא", "מצית", "לאשתעויי", "דינא", "בהדייהו"]
def context37bp28 : List String := ["אמר", "לך", "ר'", "אבא", "אנא", "דאמרי", "אפילו", "כאדמון", "עד", "כאן", "לא", "קאמר", "אדמון", "התם", "אלא", "משום", "דא\"ל", "ממה", "נפשך"]
def context38ap1 : List String := ["דרכי", "חד", "גבך", "הוא", "אבל", "הכא", "מי", "איכא", "למימר", "הכי"]
def words : List String := paragraph10 ++ paragraph26

def hiddenPlan (trust intendsDeparture : Bool) := trust && intendsDeparture
def certainRoute (claims : List Bool) := claims.all id

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-yevamot-37b» then decide ((words.drop 1).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-abba» then decide ((words.drop 27).take 3 = ["ר'", "אבא", "דאמר"]) else
  if p = «rav» then decide ((context37bp21.drop 2).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yirmeyah» then decide ((context37bp21.drop 7).take 2 = ["ירמיה", "אמר"]) else
  if p = «admon» then decide ((context37bp25.drop 6).take 2 = ["אדמון", "סבר"]) else
  false

theorem trustAtMarriage (t d : Bool) :
    (inPassage «eliezer-ben-yaakov-yevamot-37b» = true ∧
     (words.drop 6).take 6 = ["לא", "ישא", "אדם", "אשתו", "ודעתו", "לגרשה"]) ∧
    (hiddenPlan t d ≠ hiddenPlan t false ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem agreementWithAdmon :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «admon» = true ∧
     (context37bp28.drop 4).take 4 = ["אנא", "דאמרי", "אפילו", "כאדמון"] ∧
     (context38ap1.drop 0).take 4 = ["דרכי", "חד", "גבך", "הוא"] ∧
     (words.drop 26).take 5 = ["לימא", "ר'", "אבא", "דאמר", "כרבנן"]) ∧
    (certainRoute [true,true,true,true] = true ∧ certainRoute [true,false] = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConcealedIntentionAndTheLostPath
