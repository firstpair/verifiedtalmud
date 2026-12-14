import VerifiedTalmud.Catalog
/-! 52b:3–4. The flags mark testimony of witnesses and ratification of the document. Rav Naḥman cites the baraita that places the burden of proof on him. -/
namespace Talmud.ProofByWitnessesOrDeed
open Catalog

def paragraph3 : List String := ["ראיה", "במאי", "רבה", "אמר", "ראיה", "בעדים", "רב", "ששת", "אמר", "ראיה", "בקיום", "השטר"]
def paragraph4 : List String := ["אמר", "ליה", "רבא", "לרב", "נחמן", "הא", "רב", "והא", "שמואל", "הא", "רבה", "והא", "רב", "ששת", "מר", "כמאן", "סבירא", "ליה", "אמר", "ליה", "אנא", "מתניתא", "ידענא", "דתניא", "אחד", "מן", "האחין", "שהיה", "נותן", "ונושא", "בתוך", "הבית", "והיו", "אונות", "ושטרות", "יוצאין", "על", "שמו", "ואמר", "שלי", "הן", "שנפלו", "לי", "מבית", "אבי", "אמא", "עליו", "להביא", "ראיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev rabbahProof (witnesses _ratified : Bool) := witnesses
abbrev sheshetProof (_witnesses ratified : Bool) := ratified

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 2 = ["רבה", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 7).take 1 = ["ששת"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["רבא", "לרב"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 16).take 1 = ["נחמן"]) else
  if p = «rav» then decide ((words.drop 17).take 2 = ["הא", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  false

theorem textualCase (w k : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 10 = ["רבה", "אמר", "ראיה", "בעדים", "רב", "ששת", "אמר", "ראיה", "בקיום", "השטר"]) ∧
    (rabbahProof w k ≠ sheshetProof w k ↔ w ≠ k) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases k <;> decide

theorem consequence (w k : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 58).take 3 = ["עליו", "להביא", "ראיה"]) ∧
    ((rabbahProof w k && sheshetProof w k) = true ↔ w = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases k <;> decide

end Talmud.ProofByWitnessesOrDeed
