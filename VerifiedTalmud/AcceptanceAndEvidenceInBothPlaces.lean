import VerifiedTalmud.Catalog
/-! 47a:3–6. Keep geographic eligibility to convert separate from proof of an asserted conversion. Use in the land as the restricted reading of the evidence requirement and compare Rabbi Yoḥanan’s ruling. -/
namespace Talmud.AcceptanceAndEvidenceInBothPlaces
open Catalog

def paragraph3 : List String := ["בארץ", "אין", "לי", "אלא", "בארץ", "בח\"ל", "מנין", "ת\"ל", "אתך", "בכל", "מקום", "שאתך", "והא", "אפיקתיה", "חדא", "מאתך", "וחדא", "מעמך"]
def paragraph4 : List String := ["וחכ\"א", "בין", "בארץ", "בין", "בח\"ל", "צריך", "להביא", "ראיה", "ואלא", "הא", "כתיב", "בארץ"]
def paragraph5 : List String := ["ההוא", "מיבעי", "ליה", "דאפילו", "בארץ", "מקבלים", "גרים", "דסד\"א", "משום", "טיבותא", "דארץ", "ישראל", "קמגיירי", "והשתא", "נמי", "דליכא", "טיבותא", "איכא", "לקט", "שכחה", "ופאה", "ומעשר", "עני", "קמ\"ל"]
def paragraph6 : List String := ["א\"ר", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "הלכה", "בין", "בארץ", "בין", "בח\"ל", "צריך", "להביא", "ראיה", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים", "מהו", "דתימא", "מסתבר", "טעמא", "דרבי", "יהודה", "דקמסייעי", "ליה", "קראי", "קמ\"ל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev accepts (inLand : Bool) := if inLand then true else true
abbrev evidence (inLand followMajority : Bool) := inLand || followMajority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 55).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 78).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["בארץ", "אין", "לי", "אלא", "בארץ", "בח\"ל", "מנין"] ∧
     (words.drop 18).take 8 = ["וחכ\"א", "בין", "בארץ", "בין", "בח\"ל", "צריך", "להביא", "ראיה"] ∧
     (words.drop 33).take 4 = ["דאפילו", "בארץ", "מקבלים", "גרים"]) ∧
    (accepts l = true ∧ evidence l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 6 = ["חייא", "בר", "אבא", "אמר", "ר'", "יוחנן"] ∧
     (words.drop 61).take 8 = ["הלכה", "בין", "בארץ", "בין", "בח\"ל", "צריך", "להביא", "ראיה"] ∧
     (words.drop 76).take 4 = ["מסתבר", "טעמא", "דרבי", "יהודה"]) ∧
    (evidence l true ≠ evidence l false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AcceptanceAndEvidenceInBothPlaces
