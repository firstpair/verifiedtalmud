import VerifiedTalmud.Catalog
/-! 21b:7–8. Assume the party responsible for giving notice would do so if a prohibition applied. Only under that responsibility does silence rule out a prohibition. Assign the duty first to the seller, then to the buyer. The seller’s behavior separates the two models exactly when there is an issue and he has not disclosed it. -/
namespace Talmud.ShmuelAndTheSellersSilence
open Catalog

def paragraph7 : List String := ["ושמואל", "אמר", "בכור", "ספק", "סבר", "לשחיטה", "קא", "בעי", "ליה", "ורבי", "יוחנן", "אמר", "חולין", "ודאין", "מאי", "טעמא", "אם", "איתא", "דלא", "בכרה", "כיון", "דאיכא", "איסורא", "אודועי", "הוה", "מודע", "ליה"]
def paragraph8 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "דאמר", "חולין", "אם", "לא", "הודיעו", "הולך", "ושוחט", "ואינו", "נמנע", "לימא", "תיהוי", "תיובתא", "דרב", "ושמואל", "התם", "במוכר", "תליא", "מילתא", "הכא", "בלוקח", "תליא", "מילתא:"]

def words : List String := paragraph7 ++ paragraph8
def consistent (duty issue warned : Bool) := !(duty && issue) || warned

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rav» then decide ((words.drop 43).take 1 = ["דרב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 20).take 7 = ["כיון", "דאיכא", "איסורא", "אודועי", "הוה", "מודע", "ליה"] ∧
     (words.drop 33).take 7 = ["אם", "לא", "הודיעו", "הולך", "ושוחט", "ואינו", "נמנע"]) ∧
    ((consistent d false false = true ∧ consistent d true false = false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 45).take 8 = ["התם", "במוכר", "תליא", "מילתא", "הכא", "בלוקח", "תליא", "מילתא:"] ∧
     (words.drop 40).take 5 = ["לימא", "תיהוי", "תיובתא", "דרב", "ושמואל"]) ∧
    (consistent true i w ≠ consistent false i w ↔ i = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

end Talmud.ShmuelAndTheSellersSilence
