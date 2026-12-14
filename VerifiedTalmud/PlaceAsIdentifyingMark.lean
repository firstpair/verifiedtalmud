import VerifiedTalmud.Catalog
/-! 23b:7–9. A true flag means another person could equally have left something at the same spot. Assume the division with Ḥiyya his son is into equal halves. The text says only to share it. -/
namespace Talmud.PlaceAsIdentifyingMark
open Catalog

def paragraph7 : List String := ["בעא", "מיניה", "רב", "ביבי", "מרב", "נחמן", "מקום", "הוי", "סימן", "או", "לא", "הוי", "סימן", "אמר", "ליה", "תניתוה", "מצא", "חביות", "של", "יין", "ושל", "שמן", "ושל", "תבואה", "ושל", "גרוגרות", "ושל", "זיתים", "הרי", "אלו", "שלו", "ואי", "ס\"ד", "דמקום", "הוי", "סימן", "לכרוז", "מקום", "אמר", "רב", "זביד", "הכא", "במאי", "עסקינן", "ברקתא", "דנהרא"]
def paragraph8 : List String := ["אמר", "רב", "מרי", "מאי", "טעמא", "אמרו", "רבנן", "רקתא", "דנהרא", "לא", "הוי", "סימן", "דאמרינן", "ליה", "כי", "היכי", "דאתרמי", "לדידך", "אתרמי", "נמי", "לחברך", "איכא", "דאמרי", "אמר", "רב", "מרי", "מאי", "טעמא", "אמרו", "רבנן", "מקום", "לא", "הוי", "סימן", "דאמרינן", "ליה", "כי", "היכי", "דאתרמי", "לדידך", "האי", "מקום", "אתרמי", "נמי", "לחברך", "האי", "מקום"]
def paragraph9 : List String := ["ההוא", "גברא", "דאשכח", "כופרא", "בי", "מעצרתא", "אתא", "לקמיה", "דרב", "א\"ל", "זיל", "שקול", "לנפשך", "חזייה", "דהוה", "קא", "מחסם", "א\"ל", "זיל", "פלוג", "ליה", "לחייא", "ברי", "מיניה", "לימא", "קא", "סבר", "רב", "מקום", "לא", "הוי", "סימן", "א\"ר", "אבא", "משום", "יאוש", "בעלים", "נגעו", "בה", "דחזא", "דקדחי", "ביה", "חלפי:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev identifies (shared : Bool) := !shared

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 1 = ["נחמן"]) else
  if p = «rav-zevid» then decide ((words.drop 40).take 1 = ["זביד"]) else
  if p = «rav» then decide ((words.drop 100).take 2 = ["לקמיה", "דרב"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 114).take 2 = ["לחייא", "ברי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 6).take 7 = ["מקום", "הוי", "סימן", "או", "לא", "הוי", "סימן"] ∧
     (words.drop 60).take 7 = ["כי", "היכי", "דאתרמי", "לדידך", "אתרמי", "נמי", "לחברך"]) ∧
    (identifies s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w h : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 103).take 3 = ["זיל", "שקול", "לנפשך"] ∧
     (words.drop 111).take 6 = ["זיל", "פלוג", "ליה", "לחייא", "ברי", "מיניה"]) ∧
    (w = 2*h → w - h = h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PlaceAsIdentifyingMark
