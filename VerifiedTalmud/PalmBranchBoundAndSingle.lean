import VerifiedTalmud.Catalog
/-! 32a:11–12. The flags mark that the item is pleasant to hold and that it is thorny. Abaye: “her ways are ways of pleasantness”, so a thorny branch is excluded. Flags: the word is read as plural, and it is written defectively. He asks: perhaps two palm branches; the answer is that “kapat” is written defectively, so one. The catalog spells his name רבה תוספאה; the text has רבא תוספאה. -/
namespace Talmud.PalmBranchBoundAndSingle
open Catalog

def paragraph11 : List String := ["ואימא", "כופרא", "אמר", "אביי", "(משלי", "ג,", "יז)", "דרכיה", "דרכי", "נועם", "וכל", "נתיבותיה", "שלום", "כתיב"]
def paragraph12 : List String := ["אמר", "ליה", "רבא", "תוספאה", "לרבינא", "ואימא", "תרתי", "כפי", "דתמרי", "כפת", "כתיב", "ואימא", "חדא", "לההוא", "כף", "קרי", "ליה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev fitForMitzva (pleasant thorny : Bool) : Bool := pleasant && !thorny
abbrev branches (writtenPlural readDefective : Bool) : Nat := if writtenPlural && !readDefective then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  if p = «rabbah-tosafaah» then decide ((words.drop 17).take 1 = ["תוספאה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-tosafaah» = true ∧
     (words.drop 7).take 7 = ["דרכיה", "דרכי", "נועם", "וכל", "נתיבותיה", "שלום", "כתיב"]) ∧
    (fitForMitzva p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-tosafaah» = true ∧
     (words.drop 23).take 2 = ["כפת", "כתיב"]) ∧
    (branches true true = 1 ∧ branches true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PalmBranchBoundAndSingle
