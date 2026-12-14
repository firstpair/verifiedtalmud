import VerifiedTalmud.Catalog
/-! 20a:16–18. A true flag marks a male. Rabbi Ḥiyya bar Abba puts the question to Rabbi Yoḥanan. A true flag means the animal is itself fit for the offering named. -/
namespace Talmud.SanctityOfTheBodyForMales
open Catalog

def paragraph16 : List String := ["א\"ל", "ר'", "חייא", "בר", "אבא", "לרבי", "יוחנן", "לרבי", "יהושע", "דאמר", "זכרים", "עצמן", "יקרבו", "עולות", "ונקבות", "היכי", "מקרבן", "שלמים", "הא", "מכח", "קדושה", "דחוייה", "קאתיין"]
def paragraph17 : List String := ["ל\"א", "א\"ל", "ר'", "חייא", "בר", "אבא", "לרבי", "יוחנן", "מדקאמר", "ר'", "יהושע", "זכרים", "עצמן", "יקרבו", "עולות", "למימרא", "דקדושת", "הגוף", "אקדשינהו", "אי", "הכי", "נקבות", "אמאי", "ימכרו", "לצרכי", "שלמים", "בעיא", "רעייה"]
def paragraph18 : List String := ["אמר", "ליה", "רבי", "יהושע", "סבר", "לה", "כרבי", "שמעון", "דאמר", "כל", "מידי", "דלא", "חזי", "ליה", "לגופיה", "לא", "נחתא", "ליה", "קדושת", "הגוף", "דתנן", "רבי", "שמעון", "אומר", "תמכר", "שלא", "במום", "(ולא", "א\"ר", "שמעון)", "כיון", "דלא", "חזיא", "נקבה", "לאשם", "לא", "נחתא", "ליה", "קדושת", "הגוף"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev offeredItself (male : Bool) := male
abbrev bodilySanctity (fitItself : Bool) := fitItself

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 1 = ["יהושע"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 58).take 1 = ["שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 4 = ["זכרים", "עצמן", "יקרבו", "עולות"]) ∧
    (offeredItself m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 60).take 11 = ["כל", "מידי", "דלא", "חזי", "ליה", "לגופיה", "לא", "נחתא", "ליה", "קדושת", "הגוף"]) ∧
    (bodilySanctity f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SanctityOfTheBodyForMales
