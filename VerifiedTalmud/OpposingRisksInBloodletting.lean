import VerifiedTalmud.Catalog
/-! 11b:1–2. In an emergency involving a firstborn animal, distinguish crossing from a safe site to a blemishing one from acting out of desperation under a total ban. Encode each danger as a possible response. For the Rabbis consider an owner who will use the safe site if allowed but otherwise risks a blemish. This isolates the direction of their argument without assigning probabilities. -/
namespace Talmud.OpposingRisksInBloodletting
open Catalog

def paragraph1 : List String := ["על", "ממונו", "אמרינן", "אי", "שרית", "ליה", "במקום", "שאין", "עושין", "בו", "מום", "אתי", "למעבד", "במקום", "שעושין", "בו", "מום"]
def paragraph2 : List String := ["ורבנן", "כל", "שכן", "דאי", "לא", "שרית", "ליה", "כלל", "אתי", "למעבד"]

def words : List String := paragraph1 ++ paragraph2
def context11ap20 : List String := ["וכל", "היכא", "דבדיל", "מיניה", "לא", "גזר", "רבי", "יהוד'", "והתניא", "בכור", "שאחזו", "דם", "אפי'", "הוא", "מת", "אין", "מקיזין", "לו", "דם", "דברי", "ר'", "יהודה"]
def context11ap21 : List String := ["וחכ\"א", "יקיז", "ובלבד", "שלא", "יטיל", "בו", "מום", "התם", "מתוך", "שאדם", "בהול"]
def danger (permitSafe siteConfusion desperate : Bool) :=
  if permitSafe then siteConfusion else desperate
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context11ap20.drop 19).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 17 = ["על", "ממונו", "אמרינן", "אי", "שרית", "ליה", "במקום", "שאין", "עושין", "בו", "מום", "אתי", "למעבד", "במקום", "שעושין", "בו", "מום"]) ∧
    (((context11ap21.drop 0).take 7 = ["וחכ\"א", "יקיז", "ובלבד", "שלא", "יטיל", "בו", "מום"] ∧ (context11ap21.drop 8).take 3 = ["מתוך", "שאדם", "בהול"]) ∧ (danger true c d = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (c d : Bool) :
    ((words.drop 17).take 10 = ["ורבנן", "כל", "שכן", "דאי", "לא", "שרית", "ליה", "כלל", "אתי", "למעבד"]) ∧
    (((context11ap21.drop 0).take 7 = ["וחכ\"א", "יקיז", "ובלבד", "שלא", "יטיל", "בו", "מום"] ∧ (context11ap21.drop 8).take 3 = ["מתוך", "שאדם", "בהול"]) ∧ ((danger false c d = true ∧ danger true c d = false) ↔ d = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.OpposingRisksInBloodletting
