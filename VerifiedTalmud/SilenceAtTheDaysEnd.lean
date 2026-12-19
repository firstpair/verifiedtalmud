import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 79a:6, 79a:9, 79a:11. Count those two readings against the additional wording that leaves room for silence meant to vex. A general extension for silence to vex would let one who knows of the power but mistakes the particular vow annul late. Rabbi Meir withholds that result. Use bathing as the disputed example of personal affliction and a prohibition on all fruit as a positive control. Restrict this to the affliction category. -/
namespace Talmud.SilenceAtTheDaysEnd
open Catalog

def paragraph6 : List String := ["ולוקים", "הא", "בשותק", "על", "מנת", "לקיים", "הא", "בשותק", "סתם", "קראי", "יתירי", "כתיבי"]
def paragraph9 : List String := ["ואמאי", "ליהוי", "כשותק", "על", "מנת", "למיקט", "תיובתא"]
def paragraph11 : List String := ["מתני׳", "ואלו", "נדרים", "שהוא", "מפר", "דברים", "שיש", "בהן", "ענוי", "נפש", "אם", "ארחץ", "ואם", "לא", "ארחץ", "אם", "אתקשט", "ואם", "לא", "אתקשט"]

def words : List String := paragraph6 ++ paragraph9 ++ paragraph11
def context79ap4 : List String := ["מתיב", "רב", "כהנא", "(במדבר", "ל,", "טו)", "ואם", "החרש", "יחריש", "לה", "אישה", "וגו'", "בשותק", "על", "מנת", "למיקט", "הכתוב", "מדבר", "אתה", "אומר", "בשותק", "על", "מנת", "למיקט", "או", "אינו", "אלא", "בשותק", "על", "מנת", "לקיים"]
def context79ap8 : List String := ["מתיב", "רב", "אשי", "יודע", "אני", "שיש", "נדרים", "אבל", "איני", "יודע", "שיש", "מפירין", "יפר", "יודע", "אני", "שיש", "מפירין", "אבל", "איני", "יודע", "שזה", "נדר", "ר\"מ", "אומר", "לא", "יפר", "וחכמים", "אומרים", "יפר"]
def context79bp1 : List String := ["אמר", "רבי", "יוסי", "אין", "אלו", "נדרי", "ענוי", "נפש", "ואלו", "הן", "נדרי", "ענוי", "נפש", "אמרה", "קונם", "פירות", "העולם", "עלי", "הרי", "זה", "יכול", "להפר", "פירות", "מדינה", "זו", "עלי", "יביא", "לה", "ממדינה", "אחרת", "פירות", "חנווני", "זה", "עלי", "אינו", "יכול", "להפר", "ואם", "לא", "היתה", "פרנסתו", "אלא", "ממנו", "הרי", "זה", "יפר", "דברי", "רבי", "יוסי"]
def reachesThird (readings : Nat) := decide (3 ≤ readings)
def late (alwaysExtend knowsPower : Bool) := alwaysExtend || !knowsPower
def pain (broad allFruit bath : Bool) := allFruit || (broad && bath)
def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context79ap4.drop 0).take 3 = ["מתיב", "רב", "כהנא"]) else
  if p = «rav-ashi» then decide ((context79ap8.drop 0).take 3 = ["מתיב", "רב", "אשי"]) else
  if p = «rabbi-meir» then decide ((context79ap8.drop 22).take 4 = ["ר\"מ", "אומר", "לא", "יפר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context79bp1.drop 0).take 8 = ["אמר", "רבי", "יוסי", "אין", "אלו", "נדרי", "ענוי", "נפש"]) else
  false

theorem extraWords  :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 6).take 6 = ["הא", "בשותק", "סתם", "קראי", "יתירי", "כתיבי"]) ∧
    (reachesThird 2 = false ∧ reachesThird 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem lateObjection  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 5 = ["ליהוי", "כשותק", "על", "מנת", "למיקט"]) ∧
    (late true true ≠ late false true ∧ late false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem scope  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 5 = ["דברים", "שיש", "בהן", "ענוי", "נפש"] ∧
     (words.drop 29).take 2 = ["אם", "ארחץ"]) ∧
    (pain true false true ≠ pain false false true ∧ pain false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SilenceAtTheDaysEnd
