import VerifiedTalmud.Catalog
/-! 14b:21–22. The flag records that the blood has been sprinkled. The statement limits the dispute to the earlier stage. His explanation addresses the stage before sprinkling, where the dispute lies. -/
namespace Talmud.DisputeBeforeSprinkling
open Catalog

def paragraph21 : List String := ["גמ׳", "א\"ר", "אלעזר", "מחלוקת", "לפני", "זריקה", "אבל", "לאחר", "זריקה", "דברי", "הכל", "הטמא", "בטומאתו", "והטהור", "יאכל"]
def paragraph22 : List String := ["ולפני", "זריקה", "במאי", "פליגי", "אמר", "רב", "פפא", "בציץ", "מרצה", "על", "אכילות", "קא", "מיפלגי"]

def words : List String := paragraph21 ++ paragraph22
abbrev disputed (afterSprinkling : Bool) := !afterSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 19).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 6).take 5 = ["אבל", "לאחר", "זריקה", "דברי", "הכל"]) ∧
    (disputed a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 6 = ["בציץ", "מרצה", "על", "אכילות", "קא", "מיפלגי"]) ∧
    (disputed a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DisputeBeforeSprinkling
