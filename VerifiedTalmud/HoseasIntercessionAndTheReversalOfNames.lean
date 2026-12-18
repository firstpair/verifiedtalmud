import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:7–8. The aligned narrative identifies Hosea. If both requests occur, give them discrete positions. The text reports intercession for Israel without stating a time for a later personal request. Track the allusions to Lo-ruhamah through compassion and Lo-ammi through restored belonging in that order. The sowing image is outside this two-name count. -/
namespace Talmud.HoseasIntercessionAndTheReversalOfNames
open Catalog

def paragraph7 : List String := ["כיון", "שידע", "שחטא", "עמד", "לבקש", "רחמים", "על", "עצמו", "אמר", "לו", "הקב\"ה", "עד", "שאתה", "מבקש", "רחמים", "על", "עצמך", "בקש", "רחמים", "על", "ישראל", "שגזרתי", "עליהם", "שלש", "גזירות", "בעבורך"]
def paragraph8 : List String := ["עמד", "ובקש", "רחמים", "ובטל", "גזירה", "והתחיל", "לברכן", "שנאמר", "(הושע", "ב,", "א)", "והיה", "מספר", "בני", "ישראל", "כחול", "הים", "וגו'", "והיה", "במקום", "אשר", "יאמר", "להם", "לא", "עמי", "אתם", "יאמר", "להם", "בני", "אל", "חי", "ונקבצו", "בני", "יהודה", "ובני", "ישראל", "יחדו", "וגו'", "(הושע", "ב,", "כה)", "וזרעתיה", "לי", "בארץ", "ורחמתי", "את", "לא", "רוחמה", "ואמרתי", "ללא", "עמי", "עמי", "אתה"]

def words : List String := paragraph7 ++ paragraph8
abbrev order1534 (people self : Nat) := people < self
abbrev reversals1534 (mercy belonging : Bool) := (if mercy then [«lo-ruhamah»] else []) ++ (if belonging then [«lo-ammi»] else [])

def inPassage (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((words.drop 34).take 3 = ["(הושע", "ב,", "א)"]) else
  if p = «lo-ruhamah» then decide ((words.drop 72).take 2 = ["לא", "רוחמה"]) else
  if p = «lo-ammi» then decide ((words.drop 75).take 2 = ["ללא", "עמי"]) else
  false

theorem textualCase (i s : Nat) :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «lo-ruhamah» = true ∧
     inPassage «lo-ammi» = true ∧
     (words.drop 11).take 10 = ["עד", "שאתה", "מבקש", "רחמים", "על", "עצמך", "בקש", "רחמים", "על", "ישראל"] ∧
     (words.drop 26).take 5 = ["עמד", "ובקש", "רחמים", "ובטל", "גזירה"]) ∧
    (order1534 i s ↔ i + 1 ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold order1534; omega

theorem consequence (m b : Bool) :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «lo-ruhamah» = true ∧
     inPassage «lo-ammi» = true ∧
     (words.drop 70).take 9 = ["ורחמתי", "את", "לא", "רוחמה", "ואמרתי", "ללא", "עמי", "עמי", "אתה"]) ∧
    (reversals1534 m b = [«lo-ruhamah»,«lo-ammi»] ↔ m = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.HoseasIntercessionAndTheReversalOfNames
