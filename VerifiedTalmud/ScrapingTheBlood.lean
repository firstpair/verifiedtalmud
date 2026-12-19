import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83b:11, 83b:12. In the discussion after Rabbi Yonatan ben Yosef and Rabbi Zeira, the knife case supplies an alternative to covering in place. Assume the blood can actually be scraped off. Within the two classes discussed, distinguish altar offerings from Temple maintenance property which still faces a redemption requirement. Physical recovery alone is insufficient. -/
namespace Talmud.ScrapingTheBlood
open Catalog

def paragraph11 : List String := ["וליגרריה", "וליכסיה", "מי", "לא", "תנן", "דם", "הניתז", "ושעל", "הסכין", "חייב", "לכסות", "אלמא", "דגריר", "ומכסי", "ליה", "הכא", "נמי", "נגרור", "ונכסי", "ליה"]
def paragraph12 : List String := ["אי", "בקדשי", "מזבח", "הכי", "נמי", "הכא", "במאי", "עסקינן", "בקדשי", "בדק", "הבית"]

def words : List String := paragraph11 ++ paragraph12
def context83bp9 : List String := ["מי", "לא", "תניא", "רבי", "יונתן", "בן", "יוסף", "אומר", "שחט", "חיה", "ואח\"כ", "שחט", "בהמה", "פטור", "מלכסות", "בהמה", "ואח\"כ", "חיה", "חייב", "לכסות"]
def context83bp10 : List String := ["כדרבי", "זירא", "דא\"ר", "זירא", "כל", "הראוי", "לבילה", "אין", "בילה", "מעכבת", "בו", "וכל", "שאינו", "ראוי", "לבילה", "בילה", "מעכבת", "בו"]
def context84ap1 : List String := ["וליפרקינהו", "וליכסינהו", "בעינן", "העמדה", "והערכה"]
def coverable (recoverable altar : Bool) := recoverable && altar
def prepare (scrape loose : Bool) := scrape || loose
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-yosef» then decide ((context83bp9.drop 3).take 4 = ["רבי", "יונתן", "בן", "יוסף"]) else
  if p = «rav-zera» then decide ((context83bp10.drop 0).take 2 = ["כדרבי", "זירא"]) else
  false

theorem knife (loose : Bool) :
    (inPassage «rabbi-yonatan-b-yosef» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 6 = ["דם", "הניתז", "ושעל", "הסכין", "חייב", "לכסות"]) ∧
    (prepare true loose = true ∧ prepare false loose = loose) := by
  refine ⟨by decide, ?_⟩
  cases loose <;> decide

theorem twoFunds  :
    ((words.drop 20).take 5 = ["אי", "בקדשי", "מזבח", "הכי", "נמי"] ∧
     (words.drop 28).take 3 = ["בקדשי", "בדק", "הבית"]) ∧
    (((context84ap1.drop 2).take 3 = ["בעינן", "העמדה", "והערכה"]) ∧ (coverable true true ≠ coverable true false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrapingTheBlood
