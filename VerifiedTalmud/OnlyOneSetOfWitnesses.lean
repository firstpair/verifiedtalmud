import VerifiedTalmud.Catalog
/-! 23b:12–13. The flag records that another set of witnesses exists. All agree it fails with a single set. The question is restated about a second set found unfit. -/
namespace Talmud.OnlyOneSetOfWitnesses
open Catalog

def paragraph12 : List String := ["אמרו", "לפניו", "רב", "אמי", "ורב", "אסי", "אין", "שם", "אלא", "כת", "אחת", "מהו"]
def paragraph13 : List String := ["אין", "שם", "אלא", "כת", "אחת", "והאמרת", "אבל", "בכת", "אחת", "דברי", "הכל", "אין", "יכול", "לפוסלן", "אלא", "נמצאת", "כת", "שניה", "קרובין", "או", "פסולין", "מהו"]

def words : List String := paragraph12 ++ paragraph13
abbrev canDisqualify (otherSet : Bool) := otherSet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 5).take 1 = ["אסי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 6).take 6 = ["אין", "שם", "אלא", "כת", "אחת", "מהו"]) ∧
    (canDisqualify false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 18).take 8 = ["אבל", "בכת", "אחת", "דברי", "הכל", "אין", "יכול", "לפוסלן"]) ∧
    (canDisqualify o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.OnlyOneSetOfWitnesses
