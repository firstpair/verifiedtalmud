import VerifiedTalmud.Catalog
/-! 73b:15–18. The first flag marks a mixture with its own kind. Only untithed produce and libation wine, marked by the flag. The second sage named with him is abbreviated in the text and not linked. -/
namespace Talmud.AnyAmountInItsOwnKind
open Catalog

def paragraph15 : List String := ["תניא", "כוותיה", "דרב", "ושמואל", "כל", "איסורין", "שבתורה", "במינן", "במשהו", "שלא", "במינן", "בנותן", "טעם"]
def paragraph16 : List String := ["תניא", "כוותיה", "דר'", "יוחנן", "ור\"ל", "כל", "איסורין", "שבתורה", "בין", "במינן", "בין", "שלא", "במינן", "בנותן", "טעם", "חוץ", "מטבל", "ויין", "נסך", "במינן", "במשהו", "שלא", "במינן", "בנותן", "טעם"]
def paragraph17 : List String := ["בשלמא", "יין", "נסך", "משום", "חומרא", "דעבודת", "כוכבים", "אלא", "טבל", "מ\"ט"]
def paragraph18 : List String := ["כהיתירו", "כך", "איסורו", "דאמר", "שמואל", "חטה", "אחת", "פוטרת", "את", "הכרי", "ותניא", "נמי", "הכי", "במה", "אמרו", "טבל", "אוסר", "בכל", "שהוא", "במינו", "שלא", "במינו", "בנותן", "טעם:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev anyAmount (sameKind tevelOrLibation followsRav : Bool) := sameKind && (followsRav || tevelOrLibation)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 4 = ["כוותיה", "דרב", "ושמואל", "כל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 4 = ["דרב", "ושמואל", "כל", "איסורין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 3 = ["כוותיה", "דר'", "יוחנן"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 9 = ["כל", "איסורין", "שבתורה", "במינן", "במשהו", "שלא", "במינן", "בנותן", "טעם"]) ∧
    (anyAmount s t true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 4 = ["חוץ", "מטבל", "ויין", "נסך"]) ∧
    (anyAmount true t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AnyAmountInItsOwnKind
