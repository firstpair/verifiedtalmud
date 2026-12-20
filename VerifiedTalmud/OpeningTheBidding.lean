import VerifiedTalmud.Catalog
import VerifiedTalmud.PurchasedInterestsAndContinuingRedemption
/-! 27a:4–5, 27a:9–11, 27a:14, 27a:17. The mirrored language answers the difficulty raised for Rav after considering Shmuel. For priests and Levites redemption stands on either side of Jubilee. Compare immediate compulsion with asking first and compelling only on refusal. Attachment to the land, the duty to redeem and the additional payment explain starting with the owner. The anonymous wording matches the isar, whose surcharge is worth a peruta. Rabbi Yose’s egg example allows a smaller surcharge. The scope is the dispute over the minimum, with payment in kind otherwise admitted. The fifth of the resulting total corresponds to a quarter of the original twenty. Hold this increment at five in the first rival bid as the next page states. -/
namespace Talmud.OpeningTheBidding
open Catalog

def paragraph4 : List String := ["ולטעמיך", "בין", "לפני", "היובל", "בין", "לאחר", "היובל", "למה", "לי", "אלא", "איידי", "דתנא", "רישא", "לפני", "היובל", "ולאחר", "היובל", "תנא", "סיפא", "נמי", "בין", "לאחר", "היובל", "בין", "לפני", "היובל"]
def paragraph5 : List String := ["ואיידי", "דתנא", "רישא", "אין", "מקדישין", "ולא", "גואלין", "תנא", "נמי", "סיפא", "מקדישין", "וגואלין:"]
def paragraph9 : List String := ["גמ׳", "המקדיש", "שדהו", "בשעה", "כו':", "אומרין", "והתניא", "כופין", "מאי", "אומרין", "נמי", "כופין", "ואיבעית", "אימא", "מעיקרא", "אומרין", "אי", "צאית", "צאית", "ואי", "לא", "כופין:"]
def paragraph10 : List String := ["שהבעלים", "נותנין", "חומש", "וכו':", "מאי", "איריא", "שהבעלים", "נותנין", "חומש", "תיפוק", "ליה", "דאיידי", "דחביבה", "עליה", "טפי", "ופריק", "לה", "ועוד", "מצות", "גאולה", "באדון"]
def paragraph11 : List String := ["חדא", "ועוד", "קאמר", "חדא", "דאיידי", "דחביבה", "עליה", "טפי", "ופריק", "לה", "ועוד", "מצות", "גאולה", "באדון", "היא", "ועוד", "שהבעלים", "נותנין", "חומש", "כו':"]
def paragraph14 : List String := ["אמר", "לו", "הגעתיך", "נמצא", "מפסיד", "איסר", "ושדהו", "לפניו:", "סתמא", "כרבנן:"]
def paragraph17 : List String := ["הבעלים", "אומרים", "בעשרים", "וכל", "אדם", "אומרים", "בעשרים", "הבעלים", "קודמין", "מפני", "שהם", "מוסיפין", "חומש", "אמר", "אחד", "הרי", "היא", "שלי", "בעשרים", "ואחת"]
def context27ap3 : List String := ["וכי", "תימא", "בשנת", "היובל", "עצמה", "הניחא", "לשמואל", "דאמר", "בשנת", "היובל", "עצמה", "לא", "קדשה", "קמ\"ל", "דכהנים", "ולוים", "מקדישין", "לעולם", "אלא", "לרב", "מאי", "איריא", "כהנים", "ולוים", "אפי'", "ישראל", "נמי"]
def context27ap8 : List String := ["מעשה", "באחד", "שהקדיש", "שדהו", "מפני", "רעתה", "אמרו", "לו", "פתח", "אתה", "ראשון", "אמר", "הרי", "היא", "שלי", "באיסר", "אמר", "רבי", "יוסי", "לא", "אמר", "זה", "באיסר", "אלא", "בביצה", "שהקדש", "נפדה", "בכסף", "ובשוה", "כסף", "אמר", "לו", "הגעתיך", "נמצא", "מפסיד", "איסר", "ושדהו", "לפניו:"]
def context27ap13 : List String := ["והא", "קי\"ל", "דשוה", "כסף", "ככסף", "דכולי", "עלמא", "שוה", "כסף", "ככסף", "והכא", "בפודין", "בדבר", "שאין", "בחומשו", "שוה", "פרוטה", "קמיפלגי", "ת\"ק", "סבר", "איסר", "דאיכא", "בחומשו", "שוה", "פרוטה", "פרקינן", "ורבי", "יוסי", "כביצה", "נמי", "פרקינן:"]
def context27bp1 : List String := ["הבעלים", "נותנין", "עשרים", "ושש", "בעשרים", "ושתים", "הבעלים", "נותנין", "עשרים", "ושבע"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph14 ++ paragraph17

def accepted (yose surchargeWorthPeruta : Bool) := yose || surchargeWorthPeruta
def compel (immediate listens : Bool) := immediate || !listens
def payment (original bid : Nat) := bid + original / 4
def entitled := PurchasedInterestsAndContinuingRedemption.redeem

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context27ap3.drop 6).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((context27ap3.drop 19).take 1 = ["לרב"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context27ap8.drop 17).take 2 = ["רבי", "יוסי"]) else
  false

theorem parallel (before : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 6 = ["בין", "לפני", "היובל", "בין", "לאחר", "היובל"] ∧
     (words.drop 33).take 5 = ["תנא", "נמי", "סיפא", "מקדישין", "וגואלין:"]) ∧
    (entitled true before = true) := by
  refine ⟨by decide, ?_⟩
  cases before <;> decide

theorem instruction (listens : Bool) :
    ((words.drop 52).take 8 = ["מעיקרא", "אומרין", "אי", "צאית", "צאית", "ואי", "לא", "כופין:"] ∧
     (words.drop 71).take 4 = ["דאיידי", "דחביבה", "עליה", "טפי"] ∧
     (words.drop 96).take 4 = ["ועוד", "שהבעלים", "נותנין", "חומש"]) ∧
    (compel true listens ≠ compel false listens ↔ listens = true) := by
  refine ⟨by decide, ?_⟩
  cases listens <;> decide

theorem coin (enough : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context27ap8.drop 23).take 2 = ["אלא", "בביצה"] ∧
     (context27ap13.drop 19).take 7 = ["סבר", "איסר", "דאיכא", "בחומשו", "שוה", "פרוטה", "פרקינן"] ∧
     (words.drop 104).take 5 = ["נמצא", "מפסיד", "איסר", "ושדהו", "לפניו:"] ∧
     (words.drop 109).take 2 = ["סתמא", "כרבנן:"]) ∧
    (accepted false true = true ∧ (accepted true enough ≠ accepted false enough ↔ enough = false)) := by
  refine ⟨by decide, ?_⟩
  cases enough <;> decide

theorem twenty (bid : Nat) :
    ((context27bp1.drop 0).take 4 = ["הבעלים", "נותנין", "עשרים", "ושש"] ∧
     (words.drop 117).take 3 = ["בעשרים", "הבעלים", "קודמין"] ∧
     (words.drop 124).take 7 = ["אמר", "אחד", "הרי", "היא", "שלי", "בעשרים", "ואחת"]) ∧
    (payment 20 20 = 25 ∧ payment 20 21 = 26 ∧ payment 20 bid = bid + 5) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

end Talmud.OpeningTheBidding
