import VerifiedTalmud.Catalog
/-! 43a:6–9. The flags mark that the colour faded in Rav Yitzḥak son of Rav Yehuda’s test and that it improved in the dough test. Unfaded wool is fit; faded wool is fit only if the dough test improves it. The flags mark purchase from a Jew and purchase from a gentile merchant. Either keeps the presumption; from a private gentile it is unfit. -/
namespace Talmud.TestingSkyBlueWithDough
open Catalog

def paragraph6 : List String := ["היכא", "דבדקנא", "בדרב", "יצחק", "בריה", "דרב", "יהודה", "לא", "איפרד", "חזותיה", "כשרה", "איפרד", "חזותיה", "בדקינן", "לה", "בדרב", "אדא", "בחמירא", "ארכסא", "אישתני", "למעליותא", "כשרה", "לגריעותא", "פסולה", "שלחו", "מתם", "שמועתא", "אהדדי", "איתמר"]
def paragraph7 : List String := ["רבי", "מני", "דייק", "וזבין", "כחומרי", "מתניתא", "א\"ל", "ההוא", "סבא", "הכי", "עבוד", "קמאי", "דקמך", "ואצלח", "עיסקייהו"]
def paragraph8 : List String := ["ת\"ר", "הלוקח", "טלית", "מצוייצת", "מן", "השוק", "מישראל", "הרי", "היא", "בחזקתה", "מן", "העובד", "כוכבים", "מן", "התגר", "כשרה", "מן", "ההדיוט", "פסולה"]
def paragraph9 : List String := ["ואע\"פ", "שאמרו", "אין", "אדם", "רשאי", "למכור", "טלית", "מצוייצת", "לעובד", "כוכבים", "עד", "שיתיר", "ציציותיה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev fitAfterTest (faded improved : Bool) : Bool := !faded || improved
abbrev presumedFit (fromJew gentileMerchant : Bool) : Bool := fromJew || gentileMerchant

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 3).take 4 = ["יצחק", "בריה", "דרב", "יהודה"]) else
  false

theorem textualCase (f i : Bool) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 7).take 4 = ["לא", "איפרד", "חזותיה", "כשרה"]) ∧
    (fitAfterTest f i = true ↔ f = false ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> decide

theorem consequence (j m : Bool) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 54).take 6 = ["מן", "העובד", "כוכבים", "מן", "התגר", "כשרה"]) ∧
    (presumedFit j m = true ↔ j = true ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases m <;> decide

end Talmud.TestingSkyBlueWithDough
