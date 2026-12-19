import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97b:14–18. Rava contrasts Rav Aḥa’s permission for Yudan’s sons with Rav Sheshet’s prohibition. In the mishna’s limiting case both births after conversion make permission surprising, and different circumstances of conception make prohibition surprising. Both readings give the emphatic word a role. The first coordinate means ordinary levirate status and the second liability for a brother’s wife. Conception after conversion entails birth after it. A finding of no liability by itself is silent about a lesser prohibition. -/
namespace Talmud.ReadingEvenForTwoBrothers
open Catalog

def paragraph14 : List String := ["והא", "קתני", "אפילו", "אי", "אמרת", "בשלמא", "אסירי", "היינו", "דקתני", "אפילו", "דאע\"ג", "דראשון", "הורתו", "שלא", "בקדושה", "ולידתו", "בקדושה", "והשני", "הורתו", "ולידתו", "בקדושה", "וכשתי", "אמהות", "דמו", "אפילו", "הכי", "אסירי", "אלא", "אי", "אמרת", "שרו", "מאי", "אפילו"]
def paragraph15 : List String := ["דאע\"ג", "דתרוייהו", "לידתן", "בקדושה", "ואתי", "לאיחלופי", "בישראל", "אפ\"ה", "שרי"]
def paragraph16 : List String := ["איכא", "דאמרי", "הכי", "נמי", "מסתברא", "דשרו", "דקתני", "אפילו", "אי", "אמרת", "בשלמא", "שרו", "היינו", "דקתני", "אפילו", "דאע\"ג", "דתרוייהו", "לידתן", "בקדושה", "דאתי", "לאיחלופי", "בישראל", "אפ\"ה", "שרו", "אלא", "אי", "אמרת", "אסירי", "מאי", "אפי'"]
def paragraph17 : List String := ["דאע\"ג", "דראשון", "הורתו", "שלא", "בקדושה", "ולידתו", "בקדושה", "והשני", "הורתו", "ולידתו", "בקדושה", "דכשתי", "אמהות", "דמי", "אפילו", "הכי", "אסירי"]
def paragraph18 : List String := ["ת\"ש", "שני", "אחים", "תאומים", "גרים", "וכן", "משוחררים", "לא", "חולצין", "ולא", "מייבמין", "ואין", "חייבין", "משום", "אשת", "אח", "היתה", "הורתן", "שלא", "בקדושה", "ולידתן", "בקדושה", "לא", "חולצין", "ולא", "מייבמין", "אבל", "חייבין", "משום", "אשת", "אח", "היתה", "הורתן", "ולידתן", "בקדושה", "הרי", "הן", "כישראלים", "לכל", "דבריהן", "קתני", "מיהת", "אין", "חייבין", "משום", "אשת", "אח", "חיובא", "ליכא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context97bp9 : List String := ["גמ׳", "בני", "יודן", "אמתא", "אשתחרור", "שרא", "להו", "רב", "אחא", "בר", "יעקב", "למינסב", "נשי", "דהדדי", "אמר", "ליה", "רבא", "והא", "רב", "ששת", "אסר", "א\"ל", "הוא", "אסר", "ואנא", "שרינא"]
def surprising (permitted sameBirth differentConception : Bool) :=
  if permitted then sameBirth else differentConception
def twins (conceived born : Bool) := (conceived && born, born)
def inPassage (p : Person) : Bool :=
  if p = «yudan-mother-of-the-freed-brothers» then decide ((context97bp9.drop 1).take 3 = ["בני", "יודן", "אמתא"]) else
  if p = «rav-aha-b-yaakov» then decide ((context97bp9.drop 7).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rav-sheshet» then decide ((context97bp9.drop 18).take 2 = ["רב", "ששת"]) else
  if p = «rava» then decide ((context97bp9.drop 16).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «yudan-mother-of-the-freed-brothers» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 3 = ["וכשתי", "אמהות", "דמו"] ∧
     (words.drop 37).take 3 = ["ואתי", "לאיחלופי", "בישראל"] ∧
     (words.drop 42).take 6 = ["איכא", "דאמרי", "הכי", "נמי", "מסתברא", "דשרו"] ∧
     (words.drop 83).take 3 = ["דכשתי", "אמהות", "דמי"]) ∧
    (surprising p true true = true ∧ surprising p true false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c b : Bool) :
    ((words.drop 90).take 4 = ["שני", "אחים", "תאומים", "גרים"] ∧
     (words.drop 115).take 5 = ["אבל", "חייבין", "משום", "אשת", "אח"] ∧
     (words.drop 124).take 5 = ["הרי", "הן", "כישראלים", "לכל", "דבריהן"]) ∧
    ((twins c b).1 = false ∧ (twins c b).2 = true ↔ c = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.ReadingEvenForTwoBrothers
