import VerifiedTalmud.Catalog
/-! 12b:9–12. Use Rav Huna’s proposed explanation for the burnt offering with all other conditions satisfied. Limit the test to the proposed inference from the pronoun. Its placement after burning blocks this inference. -/
namespace Talmud.BenAzzaiAndThePositionOfIt
open Catalog

def paragraph9 : List String := ["לא", "הוסיף", "בן", "עזאי", "אלא", "העולה:"]
def paragraph10 : List String := ["אמר", "רב", "הונא", "מאי", "טעמא", "דבן", "עזאי", "(ויקרא", "א,", "יג)", "עולה", "הוא", "אשה", "ריח", "ניחוח", "לה'", "היא", "לשמה", "כשרה", "שלא", "לשמה", "פסולה"]
def paragraph11 : List String := ["אשם", "נמי", "כתיב", "ביה", "הוא"]
def paragraph12 : List String := ["ההוא", "לאחר", "הקטרת", "אימורים", "הוא", "דכתיב"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev invalidated (afterBurn proper : Bool) := !afterBurn && !proper

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 2).take 2 = ["בן", "עזאי"]) else
  if p = «rav-huna» then decide ((words.drop 7).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["לא", "הוסיף", "בן", "עזאי", "אלא", "העולה:"] ∧
     (words.drop 6).take 7 = ["אמר", "רב", "הונא", "מאי", "טעמא", "דבן", "עזאי"] ∧
     (words.drop 22).take 6 = ["היא", "לשמה", "כשרה", "שלא", "לשמה", "פסולה"]) ∧
    (invalidated false p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 28).take 5 = ["אשם", "נמי", "כתיב", "ביה", "הוא"] ∧
     (words.drop 33).take 6 = ["ההוא", "לאחר", "הקטרת", "אימורים", "הוא", "דכתיב"]) ∧
    (invalidated true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BenAzzaiAndThePositionOfIt
