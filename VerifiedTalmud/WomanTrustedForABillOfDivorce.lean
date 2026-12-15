import VerifiedTalmud.Catalog
/-! 3a:13–15. The flags mark a bill of divorce (rather than an ordinary document) and that the attester is a woman or an interested party. For ordinary documents a woman or interested party is not trusted; for “before me it was written” they are. The flags mark ratification by one witness and documents that look alike. Rava: since witnesses who say “we know” are trusted here too, people would confuse it with ratifying ordinary documents by one witness. -/
namespace Talmud.WomanTrustedForABillOfDivorce
open Catalog

def paragraph13 : List String := ["ורבה", "מי", "דמי", "התם", "ידעינן", "הכא", "בפני"]
def paragraph14 : List String := ["התם", "אשה", "לא", "מהימנא", "הכא", "אשה", "מהימנא", "התם", "בעל", "דבר", "לא", "מהימן", "הכא", "בעל", "דבר", "מהימן"]
def paragraph15 : List String := ["ורבא", "אמר", "לך", "אטו", "הכא", "כי", "אמרי", "ידעינן", "מי", "לא", "מהימני", "וכיון", "דכי", "אמרי", "ידעינן", "מהימני", "אתי", "לאיחלופי", "בקיום", "שטרות", "דעלמא", "בעד", "אחד"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev trusted (forBillOfDivorce womanOrParty : Bool) : Bool := forBillOfDivorce || !womanOrParty
abbrev confusion (oneWitness looksSame : Bool) : Bool := oneWitness && looksSame

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["ורבה"]) else
  if p = «rava» then decide ((words.drop 23).take 1 = ["ורבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["התם", "אשה", "לא", "מהימנא", "הכא", "אשה", "מהימנא"]) ∧
    (trusted true true = true ∧ trusted false true = false ∧ trusted g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 7 = ["אתי", "לאיחלופי", "בקיום", "שטרות", "דעלמא", "בעד", "אחד"]) ∧
    (confusion true true = true ∧ confusion o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WomanTrustedForABillOfDivorce
