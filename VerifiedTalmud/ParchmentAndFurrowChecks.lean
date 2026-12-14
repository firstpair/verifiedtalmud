import VerifiedTalmud.Catalog
/-! 35a:4–5. The first flag selects Rav Dimi of Nehardea’s view; the second marks a division that is already recognizable. Abaye requires it in every case. The first flag selects Rav Dimi’s view; the second marks that the pen itself reveals a flaw. Abaye requires an examination. -/
namespace Talmud.ParchmentAndFurrowChecks
open Catalog

def paragraph4 : List String := ["וצריך", "שיגיע", "חריץ", "למקום", "התפר", "רב", "דימי", "מנהרדעא", "אמר", "כיון", "דמנכר", "לא", "צריך"]
def paragraph5 : List String := ["ואמר", "אביי", "האי", "קילפא", "דתפילין", "צריך", "למיבדקיה", "דדילמא", "אית", "בה", "ריעותא", "ובעינא", "כתיבה", "תמה", "וליכא", "רב", "דימי", "מנהרדעא", "אמר", "לא", "צריך", "קולמוסא", "בדיק", "לה"]

def words : List String := paragraph4 ++ paragraph5
abbrev furrowRequired (dimiView recognizable : Bool) : Bool := !(dimiView && recognizable)
abbrev mustInspect (dimiView quillTests : Bool) : Bool := !(dimiView && quillTests)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  if p = «rav-dimi-of-nehardea» then decide ((words.drop 6).take 2 = ["דימי", "מנהרדעא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 0).take 5 = ["וצריך", "שיגיע", "חריץ", "למקום", "התפר"] ∧
     (words.drop 9).take 4 = ["כיון", "דמנכר", "לא", "צריך"]) ∧
    (furrowRequired false r = true ∧ furrowRequired true true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (q : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 15).take 5 = ["האי", "קילפא", "דתפילין", "צריך", "למיבדקיה"] ∧
     (words.drop 34).take 3 = ["קולמוסא", "בדיק", "לה"]) ∧
    (mustInspect false q = true ∧ mustInspect true true = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.ParchmentAndFurrowChecks
