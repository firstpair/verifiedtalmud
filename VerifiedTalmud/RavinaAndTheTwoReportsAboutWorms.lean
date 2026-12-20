import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67b:11. The preceding reports use different spellings, Sheshet and Sheisha son of Rav Idi. Rav Ashi’s observation is weighed against their explanations. Treat external entry as the final ruling’s premise. It bars the case independently of the host distinction. This is the text’s classification. Ravina’s request to his mother is questioned by Rav Mesharshiya son of Rav Aḥa. In the explanation about gathering fish, the distinction matters for the second group in the text, treated as arising within the host. -/
namespace Talmud.RavinaAndTheTwoReportsAboutWorms
open Catalog

def words : List String := ["והלכתא", "קוקיאני", "אסירי", "מ\"ט", "מינם", "ניים", "ועיילי", "ליה", "באוסייה", "תולעים", "דרני", "דבשרא", "אסירי", "דכוורי", "שריין"]
def context67bp8 : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "קוקיאני", "אסירי", "מאי", "טעמא", "מעלמא", "אתו"]
def context67bp10 : List String := ["איכא", "דאמרי", "אמר", "רב", "שישא", "בריה", "דרב", "אידי", "קוקיאני", "שרו", "מאי", "טעמא", "מיניה", "גבלי", "אמר", "רב", "אשי", "פשיטא", "דאי", "מעלמא", "קא", "אתו", "לישתכחו", "דרך", "בית", "הריעי"]
def context67bp9 : List String := ["מתקיף", "לה", "רב", "אשי", "אי", "מעלמא", "אתו", "לישתכחו", "דרך", "בית", "הריעי"]
def context67bp12 : List String := ["אמר", "לה", "רבינא", "לאימיה", "אבלע", "לי", "ואנא", "איכול", "א\"ל", "רב", "משרשיא", "בריה", "דרב", "אחא", "לרבינא", "מאי", "שנא", "מהא", "דתניא", "(ויקרא", "יא,", "יא)", "ואת", "נבלתם", "תשקצו", "לרבות", "את", "הדרנים", "שבבהמה"]
def context67bp13 : List String := ["א\"ל", "הכי", "השתא", "בהמה", "בשחיטה", "הוא", "דמשתריא", "והני", "מדלא", "קא", "מהניא", "להו", "שחיטה", "באיסורייהו", "קיימן", "אבל", "דגים", "באסיפה", "בעלמא", "מישתרי", "והני", "כי", "קא", "גבלן", "בהיתרא", "קא", "גבלן"]


def barred (outside fish : Bool) := outside || !fish

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((context67bp8.drop 1).take 5 = ["רב", "ששת", "בריה", "דרב", "אידי"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((context67bp10.drop 3).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  if p = «rav-ashi» then decide ((context67bp9.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «ravina-(i)» then decide ((context67bp12.drop 2).take 1 = ["רבינא"]) else
  if p = «mother-of-ravina-chullin» then decide ((context67bp12.drop 3).take 1 = ["לאימיה"]) else
  if p = «rav-mesharshiya-b-rav-aha» then decide ((context67bp12.drop 9).take 5 = ["רב", "משרשיא", "בריה", "דרב", "אחא"]) else
  false

theorem twoReadings (fish : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 9 = ["והלכתא", "קוקיאני", "אסירי", "מ\"ט", "מינם", "ניים", "ועיילי", "ליה", "באוסייה"]) ∧
    (barred true fish = true ∧ (barred true fish ≠ barred false fish ↔ fish = true)) := by
  refine ⟨by decide, ?_⟩
  cases fish <;> decide

theorem host (exterior : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mother-of-ravina-chullin» = true ∧
     inPassage «rav-mesharshiya-b-rav-aha» = true ∧
     (context67bp13.drop 15).take 5 = ["אבל", "דגים", "באסיפה", "בעלמא", "מישתרי"] ∧
     (words.drop 9).take 6 = ["תולעים", "דרני", "דבשרא", "אסירי", "דכוורי", "שריין"]) ∧
    (barred exterior false ≠ barred exterior true ↔ exterior = false) := by
  refine ⟨by decide, ?_⟩
  cases exterior <;> decide

end Talmud.RavinaAndTheTwoReportsAboutWorms
