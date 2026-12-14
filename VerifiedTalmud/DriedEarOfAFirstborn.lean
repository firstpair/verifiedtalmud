import VerifiedTalmud.Catalog
/-! 37b:8. The flags mark an ear that gives no drop of blood when pierced, one that crumbles, and Rabbi Yose ben HaMeshullam’s view. On the first view the drop of blood decides. He requires the ear to be so dry that it crumbles. -/
namespace Talmud.DriedEarOfAFirstborn
open Catalog

def words : List String := ["נקבה", "מלא", "וכו':", "ת\"ר", "כמה", "נקיבת", "האוזן", "מלא", "כרשינה", "ר'", "יוסי", "בר'", "יהודה", "אומר", "בכעדשה", "ואיזו", "היא", "יבשה", "שאם", "תינקב", "ואינה", "מוציאה", "טיפת", "דם", "ר'", "יוסי", "בן", "המשולם", "אומר", "יבשה", "כדי", "שתהא", "נפרכת"]

abbrev dryEar (noBloodDrop crumbles yoseBenMeshullamView : Bool) : Bool := if yoseBenMeshullamView then crumbles else noBloodDrop

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 9).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 24).take 4 = ["ר'", "יוסי", "בן", "המשולם"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 18).take 6 = ["שאם", "תינקב", "ואינה", "מוציאה", "טיפת", "דם"]) ∧
    (dryEar true c false = true ∧ dryEar false c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 24).take 9 = ["ר'", "יוסי", "בן", "המשולם", "אומר", "יבשה", "כדי", "שתהא", "נפרכת"]) ∧
    (dryEar n true true = true ∧ dryEar n false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DriedEarOfAFirstborn
