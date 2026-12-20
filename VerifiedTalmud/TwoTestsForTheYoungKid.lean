import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 84a:5, 84a:12. Separate the mature-ox criterion from the opinion adding the ends of the shoulder blades and cartilage. Only listed additions failing the first test matter. Limit the act choices to bone breaking and leaving meat. Rabbi Yehuda and Rabbi Yaakov give different grounds for the latter exemption. In these cases, losing purity matters to the penalty only for breaking. -/
namespace Talmud.TwoTestsForTheYoungKid
open Catalog

def paragraph5 : List String := ["אלא", "תנאי", "היא", "והכי", "קתני", "כל", "הנאכל", "בשור", "הגדול", "יאכל", "בגדי", "הרך", "ושאינו", "נאכל", "לא", "וי\"א", "אף", "ראשי", "כנפים", "והסחוסים"]
def paragraph12 : List String := ["מתני׳", "השובר", "את", "העצם", "בפסח", "הטהור", "הרי", "זה", "לוקה", "ארבעים", "אבל", "המותיר", "בטהור", "והשובר", "בטמא", "אינו", "לוקה", "את", "הארבעים:"]
def context84ap4 : List String := ["גמ׳", "רבה", "רמי", "תנן", "כל", "הנאכל", "בשור", "הגדול", "יאכל", "בגדי", "הרך", "ושאינו", "נאכל", "לא", "אימא", "סיפא", "ראשי", "כנפים", "והסחוסים", "והא", "הני", "לא", "מתאכלי", "בשור", "הגדול"]
def context84ap13 : List String := ["גמ׳", "בשלמא", "מותיר", "בטהור", "דתניא", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "והנותר", "ממנו", "עד", "בקר", "וגו'", "בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "שאין", "לוקה", "דברי", "רבי", "יהודה"]
def context84ap14 : List String := ["רבי", "יעקב", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "דהוה", "ליה", "לאו", "שאין", "בו", "מעשה", "ואין", "לוקין", "עליו", "אלא", "שובר", "בטמא", "מנלן", "דאמר", "קרא", "(שמות", "יב,", "מו)", "ועצם", "לא", "תשברו", "בו", "בו", "בכשר", "ולא", "בפסול"]
def words : List String := paragraph5 ++ paragraph12

def edible (adult special broad : Bool) := adult || (special && broad)
def lashes (breaks pure : Bool) := breaks && pure

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context84ap4.drop 1).take 2 = ["רבה", "רמי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context84ap13.drop 29).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yaakov-pesachim-84a» then decide ((context84ap14.drop 0).take 2 = ["רבי", "יעקב"]) else
  false

theorem cartilage (a s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 7 = ["כל", "הנאכל", "בשור", "הגדול", "יאכל", "בגדי", "הרך"] ∧
     (words.drop 15).take 5 = ["וי\"א", "אף", "ראשי", "כנפים", "והסחוסים"]) ∧
    (edible a s true ≠ edible a s false ↔ a = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem noAct (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-pesachim-84a» = true ∧
     (context84ap14.drop 12).take 4 = ["לאו", "שאין", "בו", "מעשה"] ∧
     (words.drop 21).take 9 = ["השובר", "את", "העצם", "בפסח", "הטהור", "הרי", "זה", "לוקה", "ארבעים"] ∧
     (words.drop 30).take 9 = ["אבל", "המותיר", "בטהור", "והשובר", "בטמא", "אינו", "לוקה", "את", "הארבעים:"]) ∧
    (lashes b true ≠ lashes b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoTestsForTheYoungKid
