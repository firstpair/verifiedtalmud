import VerifiedTalmud.Catalog
/-! 154b:12–13. The first flag says the ruling follows Rabbi Meir, the second that the witnesses ratified their signatures. Rabbi Meir says they are not believed; the Rabbis say they are. The Gemara then reverses the opinions. The first flag says the view is Rabbi Yoḥanan’s as stated, the second that the Gemara reverses the opinions of Rabbi Yoḥanan and Reish Lakish. Witnesses are needed exactly when one of the two holds. -/
namespace Talmud.ReverseMeirAndTheRabbisOnSignatures
open Catalog

def paragraph12 : List String := ["והא", "איפכא", "תנן", "וחכמים", "אומרים", "המוציא", "מחבירו", "עליו", "הראיה", "איפוך", "והא", "תניא", "אין", "נאמנין", "לפוסלו", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "נאמנין", "איפוך"]
def paragraph13 : List String := ["והא", "רבי", "יוחנן", "ראיה", "בעדים", "קאמר", "איפוך", "לימא", "ליפוך", "נמי", "תיובתא", "לא"]

def words : List String := paragraph12 ++ paragraph13
abbrev believedToInvalidate (meirView ratifiedSignatures : Bool) : Bool := ratifiedSignatures && !meirView
abbrev proofByWitnesses (yochananSide reversed : Bool) : Bool := xor yochananSide reversed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 9 = ["אין", "נאמנין", "לפוסלו", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "נאמנין"]) ∧
    (believedToInvalidate true true = false ∧ believedToInvalidate false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 7 = ["והא", "רבי", "יוחנן", "ראיה", "בעדים", "קאמר", "איפוך"]) ∧
    (proofByWitnesses a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ReverseMeirAndTheRabbisOnSignatures
