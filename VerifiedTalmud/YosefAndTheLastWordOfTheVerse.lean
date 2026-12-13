import VerifiedTalmud.Catalog
/-! 56a:8–9. Compare the penultimate word of the quoted verse with the noun in the question. The words match exactly. The conjunction belongs to the preceding word. The literal form occurs in the question, followed by a related form in the explanation. The same three central root letters can be read in order once the internal vav is allowed for. -/
namespace Talmud.YosefAndTheLastWordOfTheVerse
open Catalog

def paragraph8 : List String := ["דא\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "כל", "היוצא", "למלחמת", "בית", "דוד", "כותב", "גט", "כריתות", "לאשתו", "שנאמר", "(שמואל", "א", "יז,", "יח)", "ואת", "עשרת", "חריצי", "החלב", "האלה", "תביא", "לשר", "האלף", "ואת", "אחיך", "תפקוד", "לשלום", "ואת", "ערובתם", "תקח"]
def paragraph9 : List String := ["מאי", "ערובתם", "תני", "רב", "יוסף", "דברים", "המעורבים", "בינו", "לבינה"]

def words : List String := paragraph8 ++ paragraph9
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def verse := paragraph8.map letters
def question := paragraph9.map letters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 5).take 1 = ["יונתן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 38).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 3 = ["ואת", "ערובתם", "תקח"] ∧
     (words.drop 35).take 2 = ["מאי", "ערובתם"] ∧
     (words.drop 40).take 4 = ["דברים", "המעורבים", "בינו", "לבינה"]) ∧
    ((verse[verse.length-2]?.getD []) = question[1]?.getD [] ∧ question[1]? = some "ערובתם".toList) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 4 = ["כותב", "גט", "כריתות", "לאשתו"] ∧
     (words.drop 35).take 5 = ["מאי", "ערובתם", "תני", "רב", "יוסף"] ∧
     (words.drop 42).take 2 = ["בינו", "לבינה"]) ∧
    (let a := question[1]?.getD []; let b := question[6]?.getD []; a ≠ b ∧ [a[0]?,a[1]?,a[3]?] = [b[2]?,b[4]?,b[5]?] ∧ a.length = 6 ∧ b.length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YosefAndTheLastWordOfTheVerse
