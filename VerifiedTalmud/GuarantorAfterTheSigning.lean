import VerifiedTalmud.Catalog
/-! 21a:1–2. A knowledgeable old man understands that the document must be transferred; a woman may not. The flags mark knowledge and a guarantor’s signature, either of which shows the transfer. A guarantor who signs after the note was signed is collected from only from free (unsold) property, which shows the document was transferred to him. The flags mark free and sold property. -/
namespace Talmud.GuarantorAfterTheSigning
open Catalog

def paragraph1 : List String := ["זקן", "שאני", "דידע", "לאקנויי"]
def paragraph2 : List String := ["אלא", "אמר", "רבא", "מהכא", "ערב", "היוצא", "לאחר", "חיתום", "שטרות", "גובה", "מנכסים", "בני", "חורין"]

def words : List String := paragraph1 ++ paragraph2
abbrev transfersDocument (knowledgeable : Bool) (guarantorSigned : Bool) : Bool := knowledgeable || guarantorSigned
abbrev collectsFrom (freeProperty soldProperty : Bool) : Bool := freeProperty && !soldProperty
abbrev prover : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["זקן", "שאני", "דידע", "לאקנויי"]) ∧
    (transfersDocument true g = true ∧ transfersDocument false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 8).take 9 = ["ערב", "היוצא", "לאחר", "חיתום", "שטרות", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (prover = «rava» ∧ collectsFrom true false = true ∧ collectsFrom true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuarantorAfterTheSigning
