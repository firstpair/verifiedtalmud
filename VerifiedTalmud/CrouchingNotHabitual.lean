import VerifiedTalmud.Catalog
/-! 33a:1–2. The flags record an animal crouching under its load and one that habitually crouches. A true flag treats the suffering of animals as a Torah concern. The Gemara assigns the baraita to Rabbi Yose HaGelili, who holds otherwise. -/
namespace Talmud.CrouchingNotHabitual
open Catalog

def paragraph1 : List String := ["(שמות", "כג,", "ה)", "רובץ", "ולא", "רבצן", "רובץ", "ולא", "עומד", "תחת", "משאו", "ולא", "מפורק", "תחת", "משאו", "משאוי", "שיכול", "לעמוד", "בו", "ואי", "אמרת", "צער", "בעלי", "חיים", "דאורייתא", "מה", "לי", "רובץ", "ומה", "לי", "רבצן", "ומה", "לי", "עומד"]
def paragraph2 : List String := ["הא", "מני", "ר'", "יוסי", "הגלילי", "היא", "דאמר", "צער", "בעלי", "חיים", "דרבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev obligated (crouching habitual : Bool) := crouching && !habitual
abbrev distinctionStands (biblical : Bool) := !biblical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 37).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (c h : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 6 = ["רובץ", "ולא", "רבצן", "רובץ", "ולא", "עומד"]) ∧
    (obligated c h = true ↔ c = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 41).take 4 = ["צער", "בעלי", "חיים", "דרבנן"]) ∧
    (distinctionStands b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CrouchingNotHabitual
