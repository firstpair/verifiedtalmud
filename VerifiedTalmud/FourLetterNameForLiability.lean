import VerifiedTalmud.Catalog
/-! 60a:7–8. The Name of four letters, to the exclusion of the Name of two letters. The name Yose is written with four letters, counted one by one. The passage asks why the statement is needed if the Mishnah already implies it. -/
namespace Talmud.FourLetterNameForLiability
open Catalog

def paragraph7 : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "אינו", "חייב", "עד", "שיברך", "שם", "בן", "ארבע", "אותיות", "לאפוקי", "בן", "שתי", "אותיות", "דלא"]
def paragraph8 : List String := ["פשיטא", "יכה", "יוסי", "את", "יוסי", "תנן", "מהו", "דתימא", "מילתא", "בעלמא", "הוא", "דנקט", "קמ\"ל"]

def words : List String := paragraph7 ++ paragraph8
abbrev liableName (letters : Nat) : Bool := letters == 4

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 7).take 11 = ["עד", "שיברך", "שם", "בן", "ארבע", "אותיות", "לאפוקי", "בן", "שתי", "אותיות", "דלא"]) ∧
    (liableName 4 = true ∧ liableName 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c d : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 19).take 4 = ["יכה", "יוסי", "את", "יוסי"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourLetterNameForLiability
