import VerifiedTalmud.Catalog
/-! 11b:13–16. The first explanation discusses Meir’s dispute with the Sages where the accused contradicts two witnesses. The alternative permits the plural formula even for one. The parallel from remarriage supplies the single-witness reading. It defeats a strict lower bound of two for the possible readings. -/
namespace Talmud.ThePluralReportAndOneWitness
open Catalog

def paragraph13 : List String := ["ומאי", "קמשמע", "לן", "מסיפא", "שמעת", "מינה", "הא", "קמשמע", "לן", "דבר", "זה", "מחלוקת", "ר\"מ", "ורבנן", "והוא", "דקמכחיש", "להו"]
def paragraph14 : List String := ["איכא", "דאמרי", "אמרו", "לו", "נמי", "חד", "קרי", "ליה", "דתנן", "האשה", "שהלך", "בעלה", "למדינת", "הים", "ובאו", "ואמרו", "לה", "מת", "בעליך", "ונישאת", "ואח\"כ", "בא", "בעלה", "תצא", "מזה", "ומזה", "דקי\"ל", "דאפילו", "בחד"]
def paragraph15 : List String := ["ממאי", "מדקתני", "סיפא", "נישאת", "שלא", "ברשות", "מותרת", "לחזור", "לו", "מאי", "שלא", "ברשות", "שלא", "ברשות", "בית", "דין", "ועד", "אחד"]
def paragraph16 : List String := ["מכלל", "דרישא", "ברשות", "ב\"ד", "ובעד", "אחד", "אלמא", "גבי", "עד", "אחד", "קתני", "אמרו", "והכא", "נמי", "דקתני", "אמרו", "לו", "משמע", "אפילו", "עד", "אחד"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev readings : List Nat := [2,1]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 6 = ["מחלוקת", "ר\"מ", "ורבנן", "והוא", "דקמכחיש", "להו"] ∧
     (words.drop 17).take 8 = ["איכא", "דאמרי", "אמרו", "לו", "נמי", "חד", "קרי", "ליה"]) ∧
    (readings.head? = some 2 ∧ readings.getLast? = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 70).take 6 = ["אלמא", "גבי", "עד", "אחד", "קתני", "אמרו"] ∧
     (words.drop 81).take 4 = ["משמע", "אפילו", "עד", "אחד"]) ∧
    (readings.all (fun n => decide (2 ≤ n)) = false ∧ readings.all (fun n => decide (1 ≤ n)) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePluralReportAndOneWitness
