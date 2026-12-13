import VerifiedTalmud.Catalog
/-! 47b:6–8. Assume each of two expressions contributes one distinct act. With placement already accounted for by the other verb, the first must supply waving. Compare a distinct-role argument for waving with an independent analogy from the word hand. Their conclusions diverge when exactly one derivation licenses waving. -/
namespace Talmud.YehudaAndTheTwoVerbsOfPlacement
open Catalog

def paragraph6 : List String := ["דתניא", "ר'", "יהודה", "אומר", "(דברים", "כו,", "י)", "והנחתו", "זו", "תנופה", "אתה", "אומר", "זו", "תנופה", "או", "אינו", "אלא", "הנחה", "ממש", "כשהוא", "אומר", "והניחו", "הרי", "הנחה", "אמור", "הא", "מה", "אני", "מקיים", "והנחתו", "זו", "תנופה"]
def paragraph7 : List String := ["ודלמא", "ר\"א", "בן", "יעקב", "היא", "דתניא", "(דברים", "כו,", "ד)", "ולקח", "הכהן", "הטנא", "מידך", "לימד", "על", "הביכורים", "שטעונין", "תנופה", "דברי", "ר\"א", "בן", "יעקב"]
def paragraph8 : List String := ["מ\"ט", "דר\"א", "בן", "יעקב", "אתיא", "יד", "יד", "משלמים", "כתיב", "הכא", "ולקח", "הכהן", "הטנא", "מידך", "וכתיב", "התם", "(ויקרא", "ז,", "ל)", "ידיו", "תביאינה", "את", "אשי", "ה'"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def accounts (placed waved : Bool) := (placed || waved) && !(placed && waved)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 3 = ["והנחתו", "זו", "תנופה"] ∧
     (words.drop 19).take 6 = ["כשהוא", "אומר", "והניחו", "הרי", "הנחה", "אמור"]) ∧
    (accounts p w = true → p = false → w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (p w analogy : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 5 = ["או", "אינו", "אלא", "הנחה", "ממש"] ∧
     (words.drop 45).take 5 = ["לימד", "על", "הביכורים", "שטעונין", "תנופה"] ∧
     (words.drop 58).take 4 = ["אתיא", "יד", "יד", "משלמים"]) ∧
    ((accounts p w && w) ≠ analogy ↔ (p = false ∧ w = true ∧ analogy = false) ∨ ((p = true ∨ w = false) ∧ analogy = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> cases analogy <;> decide

end Talmud.YehudaAndTheTwoVerbsOfPlacement
