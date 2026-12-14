import VerifiedTalmud.Catalog
/-! 74b:4–6. The first flag says the sin was public, the second that she took an active part. She was like natural ground, passive, so the obligation did not apply. The first flag says the sin was public, the second that the gentiles demanded it for their own pleasure. A demand for their own pleasure does not require martyrdom, as with the coal shovels given to the Persian priests. -/
namespace Talmud.EstherAsNaturalGround
open Catalog

def paragraph4 : List String := ["והא", "אסתר", "פרהסיא", "הואי", "אמר", "אביי", "אסתר", "קרקע", "עולם", "היתה"]
def paragraph5 : List String := ["רבא", "אמר", "הנאת", "עצמן", "שאני"]
def paragraph6 : List String := ["דאי", "לא", "תימא", "הכי", "הני", "קוואקי", "ודימוניקי", "היכי", "יהבינן", "לה", "אלא", "הנאת", "עצמן", "שאני", "הכא", "נמי", "הנאת", "עצמן", "שאני"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustDieAbaye (publicSin active : Bool) := publicSin && active
abbrev mustDieRava (publicSin forTheirPleasure : Bool) := publicSin && !forTheirPleasure

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 3 = ["אמר", "אביי", "אסתר"]) else
  if p = «esther» then decide ((words.drop 6).take 3 = ["אסתר", "קרקע", "עולם"]) else
  if p = «rava» then decide ((words.drop 10).take 3 = ["רבא", "אמר", "הנאת"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «esther» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["אסתר", "קרקע", "עולם", "היתה"]) ∧
    (mustDieAbaye p a = true ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «esther» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["הנאת", "עצמן", "שאני"]) ∧
    (mustDieRava p f = true ↔ p = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.EstherAsNaturalGround
