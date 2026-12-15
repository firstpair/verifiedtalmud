import VerifiedTalmud.Catalog
/-! 154a:8–9. Rabba (rabbah-b-nachmani) says the proof is by witnesses, and Abaye asks him why the deed’s wording does not decide. The flag marks witnesses. The wording can be read either way, so the property stays with its last known owner. The first flag marks an ambiguous deed, the second the last owner. -/
namespace Talmud.RabbaProofThatTheGiverWasHealthy
open Catalog

def paragraph8 : List String := ["וכן", "אמר", "רבה", "ראיה", "בעדים", "א\"ל", "אביי", "מאי", "טעמא", "אי", "נימא", "מדכולהו", "כתיב", "בהו", "כד", "הוה", "מהלך", "על", "רגלוהי", "בשוקא", "ובהא", "לא", "כתיב", "בה", "שמע", "מינה", "שכיב", "מרע", "הוי", "אדרבה", "מדכולהו", "כתיב", "בהו", "כד", "קציר", "ורמי", "בערסיה", "והא", "לא", "כתיב", "בה", "שמע", "מינה", "בריא", "הוי"]
def paragraph9 : List String := ["איכא", "למימר", "הכי", "ואיכא", "למימר", "הכי", "אוקי", "ממונא", "בחזקת", "מריה"]

def words : List String := paragraph8 ++ paragraph9
abbrev proofBy (p : Person) (witnesses : Bool) : Bool := decide (p = «rabbah-b-nachmani») && witnesses
abbrev owner (ambiguous lastOwner : Bool) : Bool := if ambiguous then lastOwner else !lastOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["וכן", "אמר", "רבה", "ראיה", "בעדים"]) ∧
    (proofBy «rabbah-b-nachmani» w = w ∧ proofBy «abaye» w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 10 = ["איכא", "למימר", "הכי", "ואיכא", "למימר", "הכי", "אוקי", "ממונא", "בחזקת", "מריה"]) ∧
    (owner true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RabbaProofThatTheGiverWasHealthy
