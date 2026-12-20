import VerifiedTalmud.Catalog
/-! 16a:9, 16a:12–13, 16a:14, 16a:15. For Rav Naḥman’s report from Rabba bar Avuh, Abaye answers Rav Amram by retaining the parent category’s redemption requirement. With the blemish assumed, that distinguishes the substitute from the firstborn and tithe comparison exactly where redemption is unavailable. The guilt offering parallel already has a rule of grazing. For the five sin offerings the tradition fixes the disposition beyond grazing and the verse supplies an explicit prohibition on consumption. Model the two conclusions separately. The alternative takes the fate of the five as given by tradition. It still needs the comparison to transfer that disposition to the substitute connected to the other phrase. The continuation exempts one generation and extends to two if the first replaces the mothers. Contrast that change with Rabban Shimon ben Gamliel’s example extending even to ten generations under continuing security. -/
namespace Talmud.ATransferThatCannotBeRedeemed
open Catalog

def paragraph9 : List String := ["וזה", "שם", "אמו", "עליו", "תמורת", "קדשים", "מיקריא", "מה", "קדשים", "לא", "מיתכלי", "אלא", "בפדיון", "אף", "תמורתן", "נמי", "לא", "מיתכלי", "אלא", "בפדיון", "והא", "לא", "אלימא", "למיתפס", "פדיונה"]
def paragraph12 : List String := ["תמורת", "אשם", "נמי", "הילכתא", "היא", "כל", "שבחטאת", "מתה", "באשם", "רועה"]
def paragraph13 : List String := ["אלא", "לעולם", "חמש", "חטאות", "מתות", "ואצטריך", "קרא", "ואצטריך", "הילכתא", "דאי", "מקרא", "הוה", "אמינא", "לרעייה", "קמ\"ל", "הילכתא", "למיתה", "ואי", "מהילכתא", "הוה", "אמינא", "היכא", "דעבד", "איקרי", "ואכל", "מהני", "חמש", "חטאות", "איסורא", "איכא", "לאו", "ליכא", "קמשמע", "לן", "דאיכא", "לאו"]
def paragraph14 : List String := ["ואיבעית", "אימא", "לאקושי", "דבר", "הבא", "ממעלי", "גרה", "לדבר", "הבא", "ממפריסי", "הפרסה", "מה", "להלן", "במיתה", "אף", "כאן", "במיתה:"]
def paragraph15 : List String := ["מתני׳", "המקבל", "צאן", "ברזל", "מן", "העובד", "כוכבים"]
def context16ap6 : List String := ["בין", "לפני", "פדיונו", "בין", "לאחר", "פדיונו", "עושה", "תמורה:", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "ותמורתו", "לאחר", "פדיונו", "מתה", "מאי", "טעמא", "היכי", "ליעביד", "ליקרביה", "מכח", "קדושה", "דחויה", "קאתיא", "ליפרקה", "לא", "אלימא", "למיתפס", "פדיונה", "הלכך", "מתה"]
def context16ap7 : List String := ["מתקיף", "לה", "רב", "עמרם", "ותיתכיל", "במומה", "לבעלים", "וכי", "מה", "בין", "זו", "לתמורת", "בכור", "ומעשר", "דתנן", "תמורת", "בכור", "ומעשר", "הן", "וולדן", "וולד", "ולדן", "עד", "סוף", "כל", "העולם", "הרי", "הן", "כבכור", "ומעשר", "ויאכלו", "במומן", "לבעלים"]
def context16ap8 : List String := ["אמר", "ליה", "אביי", "זה", "שם", "אמו", "עליו", "וזה", "שם", "אמו", "עליו", "זה", "כולו", "תמורת", "בכור", "ומעשר", "מיקריא", "מה", "בכור", "ומעשר", "במומן", "מיתאכלן", "לבעלים", "אף", "תמורתן", "מיתאכלא"]
def context16bp1 : List String := ["ולדותיהן", "פטורין", "ולדי", "ולדותיהן", "חייבין", "העמיד", "ולדותיהן", "תחת", "אמותיהן", "ולדי", "ולדות", "פטורין", "וולדי", "וולדי", "וולדות", "חייבים", "רשב\"ג", "אומר", "אפילו", "עד", "עשרה", "פטורים", "שאחריותן", "לעובד", "כוכבים"]
def context16ap10 : List String := ["תניא", "כוותיה", "דרב", "נחמן", "מנין", "לתמורת", "פסולי", "המוקדשין", "שמתה", "תלמוד", "לומר", "(ויקרא", "יא,", "ד)", "ממעלי", "הגרה", "טמא", "האי", "מיבעי", "ליה", "לחמש", "חטאות", "מתות", "ההוא", "(ויקרא", "יא,", "ד)", "ממפריסי", "הפרסה", "טמא", "נפקא"]
def context16ap11 : List String := ["תניא", "נמי", "הכי", "מנין", "לחמש", "חטאות", "מתות", "תלמוד", "לומר", "ממפריסי", "הפרסה", "טמא", "חמש", "חטאות", "מתות", "הילכתא", "גמירי", "לה", "אלא", "כי", "אתא", "קרא", "לתמורת", "אשם"]
def words : List String := paragraph9 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def eat (needsRedemption canRedeem : Bool) := !needsRedemption || canRedeem
def determination (tradition verse : Bool) := (tradition, verse)
def followsAnalogy (compared sourceAssigned : Bool) := compared && sourceAssigned
def ordinaryExempt (replaceFirst : Bool) (generation : Nat) :=
  0 < generation ∧ generation ≤ if replaceFirst then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context16ap6.drop 8).take 2 = ["אמר", "ר\"נ"]) else
  if p = «rabbah-b-avuha» then decide ((context16ap6.drop 10).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  if p = «rav-amram» then decide ((context16ap7.drop 2).take 2 = ["רב", "עמרם"]) else
  if p = «abaye» then decide ((context16ap8.drop 2).take 1 = ["אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context16bp1.drop 16).take 1 = ["רשב\"ג"]) else
  false

theorem substitution (redeem : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["מה", "קדשים", "לא", "מיתכלי", "אלא", "בפדיון"] ∧
     (words.drop 20).take 5 = ["והא", "לא", "אלימא", "למיתפס", "פדיונה"]) ∧
    (eat true redeem ≠ eat false redeem ↔ redeem = false) := by
  refine ⟨by decide, ?_⟩
  cases redeem <;> decide

theorem independent (oral written : Bool) :
    ((context16ap11.drop 12).take 6 = ["חמש", "חטאות", "מתות", "הילכתא", "גמירי", "לה"] ∧
     (words.drop 30).take 5 = ["כל", "שבחטאת", "מתה", "באשם", "רועה"] ∧
     (words.drop 44).take 5 = ["דאי", "מקרא", "הוה", "אמינא", "לרעייה"] ∧
     (words.drop 67).take 4 = ["קמשמע", "לן", "דאיכא", "לאו"]) ∧
    (determination oral written = (true,true) ↔ oral = true ∧ written = true) := by
  refine ⟨by decide, ?_⟩
  cases oral <;> cases written <;> decide

theorem alternative (link : Bool) :
    ((context16ap10.drop 5).take 4 = ["לתמורת", "פסולי", "המוקדשין", "שמתה"] ∧
     (context16ap11.drop 12).take 6 = ["חמש", "חטאות", "מתות", "הילכתא", "גמירי", "לה"] ∧
     (words.drop 73).take 9 = ["לאקושי", "דבר", "הבא", "ממעלי", "גרה", "לדבר", "הבא", "ממפריסי", "הפרסה"]) ∧
    (followsAnalogy link true = true ↔ link = true) := by
  refine ⟨by decide, ?_⟩
  cases link <;> decide

theorem flock (g : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context16bp1.drop 0).take 5 = ["ולדותיהן", "פטורין", "ולדי", "ולדותיהן", "חייבין"] ∧
     (words.drop 89).take 6 = ["המקבל", "צאן", "ברזל", "מן", "העובד", "כוכבים"]) ∧
    ((ordinaryExempt true g ∧ ¬ordinaryExempt false g ↔ g = 2) ∧ ¬ordinaryExempt true 10) := by
  refine ⟨by decide, ?_⟩
  simp [ordinaryExempt]
  omega

end Talmud.ATransferThatCannotBeRedeemed
