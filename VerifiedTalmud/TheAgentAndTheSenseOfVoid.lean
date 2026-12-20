import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32a:8, 32a:10. The mishna treats personal and delegated notice alike. Assuming an operative statement reaches the intended party, changing from personal to delegated notice preserves the effect. Arrival after delivery is a different issue. Separate cancellation or refusal from merely asserting an existing defect. Abaye explains the ambiguous form by context after the gift comparison, attributed to Rabba bar Aivu from Rav Sheshet or alternatively to Rabba bar Avuha. -/
namespace Talmud.TheAgentAndTheSenseOfVoid
open Catalog

def paragraph8 : List String := ["או", "ששלח", "אצלה", "שליח", "למה", "לי", "מהו", "דתימא", "איהו", "הוא", "דלא", "טרח", "אדעתא", "לצעורה", "אבל", "שליח", "דלא", "איכפת", "ליה", "כי", "טרח", "ודאי", "לצעורה", "קא", "מיכוין", "קמ\"ל"]
def paragraph10 : List String := ["ת\"ר", "בטל", "הוא", "אי", "איפשי", "בו", "דבריו", "קיימין", "פסול", "הוא", "אינו", "גט", "לא", "אמר", "כלום"]
def context32ap12 : List String := ["אמר", "אביי", "בטל"]
def context32ap11 : List String := ["למימרא", "דבטל", "לישנא", "דלבטיל", "משמע", "והאמר", "רבה", "בר", "איבו", "אמר", "רב", "ששת", "ואמרי", "לה", "אמר", "רבה", "בר", "אבוה", "מקבל", "מתנה", "שאמר", "לאחר", "שבאתה", "מתנה", "לידו", "מתנה", "זו", "מבוטלת", "תיבטל", "אי", "איפשי", "בה", "לא", "אמר", "כלום", "בטלה", "היא", "אינה", "מתנה", "דבריו", "קיימין", "אלמא", "בטל", "מעיקרא", "משמע"]
def context32ap3 : List String := ["מתני׳", "השולח", "גט", "לאשתו", "והגיע", "בשליח", "או", "ששלח", "אחריו", "שליח", "ואמר", "לו", "גט", "שנתתי", "לך", "בטל", "הוא", "הרי", "זה", "בטל", "קידם", "אצל", "אשתו", "או", "ששלח", "אצלה", "שליח", "ואמר", "לה", "גט", "ששלחתי", "לך", "בטל", "הוא", "הרי", "זה", "בטל", "אם", "משהגיע", "גט", "לידה", "שוב", "אינו", "יכול", "לבטלו"]
def context32ap9 : List String := ["אם", "משהגיע", "גט", "לידה", "אינו", "יכול", "לבטלו", "פשיטא", "לא", "צריכא", "דמהדר", "עליה", "מעיקרא", "לבטולי", "מהו", "דתימא", "איגלאי", "מלתא", "למפרע", "דבטולי", "בטליה", "קמ\"ל:"]
def context32bp1 : List String := ["שתי", "לשונות", "משמע", "משמע", "דבטל", "ומשמע", "דליבטיל", "גבי", "גט", "לישנא", "דמהני", "ביה", "קאמר", "גבי", "מתנה", "לישנא", "דמהני", "בה", "קאמר"]
def words : List String := paragraph8 ++ paragraph10

inductive Phrase where
  | voidNow | refuse | flawed | noBill
  deriving DecidableEq
open Phrase
def cancels (timely byProxy suspectDelay : Bool) := timely && !(byProxy && suspectDelay)
def performative (p : Phrase) := p == voidNow || p == refuse

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context32ap12.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabba-bar-aivu» then decide ((context32ap11.drop 6).take 3 = ["רבה", "בר", "איבו"]) else
  if p = «rav-sheshet» then decide ((context32ap11.drop 9).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbah-b-avuha» then decide ((context32ap11.drop 14).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem motive (t p : Bool) :
    ((context32ap3.drop 23).take 4 = ["או", "ששלח", "אצלה", "שליח"] ∧
     (context32ap9.drop 0).take 7 = ["אם", "משהגיע", "גט", "לידה", "אינו", "יכול", "לבטלו"] ∧
     (words.drop 0).take 6 = ["או", "ששלח", "אצלה", "שליח", "למה", "לי"] ∧
     (words.drop 21).take 5 = ["ודאי", "לצעורה", "קא", "מיכוין", "קמ\"ל"]) ∧
    (cancels t true false = cancels t false false ∧ (cancels t p true ≠ cancels t p false ↔ t = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

theorem forms (x : Phrase) :
    (inPassage «abaye» = true ∧
     inPassage «rabba-bar-aivu» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (context32bp1.drop 0).take 3 = ["שתי", "לשונות", "משמע"] ∧
     (words.drop 27).take 7 = ["בטל", "הוא", "אי", "איפשי", "בו", "דבריו", "קיימין"] ∧
     (words.drop 34).take 7 = ["פסול", "הוא", "אינו", "גט", "לא", "אמר", "כלום"]) ∧
    ([voidNow,refuse,flawed,noBill].filter performative = [voidNow,refuse] ∧ (performative x = false ↔ x = flawed ∨ x = noBill)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheAgentAndTheSenseOfVoid
