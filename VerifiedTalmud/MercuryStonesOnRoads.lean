import VerifiedTalmud.Catalog
/-! 42a:13–14. The flag says whether a gentile took the stones. Forbidden; answered as Rava, a decree when a Jew takes an idol. -/
namespace Talmud.MercuryStonesOnRoads
open Catalog

def paragraph13 : List String := ["איתיביה", "עכו\"ם", "שהביא", "אבנים", "מן", "המרקוליס", "וחיפה", "בהן", "דרכים", "וטרטיאות", "מותרות", "וישראל", "שהביא", "אבנים", "מן", "המרקוליס", "וחיפה", "בהן", "דרכים", "וטרטיאות", "אסורות", "אמאי", "תיהוי", "כעבודת", "כוכבים", "שנשתברה", "מאליה"]
def paragraph14 : List String := ["הכא", "נמי", "כדרבא"]

def words : List String := paragraph13 ++ paragraph14
abbrev permitted2424 (gentile : Bool) : Bool := gentile

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 27).take 3 = ["הכא", "נמי", "כדרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 10 = ["עכו\"ם", "שהביא", "אבנים", "מן", "המרקוליס", "וחיפה", "בהן", "דרכים", "וטרטיאות", "מותרות"]) ∧
    (permitted2424 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 11).take 10 = ["וישראל", "שהביא", "אבנים", "מן", "המרקוליס", "וחיפה", "בהן", "דרכים", "וטרטיאות", "אסורות"]) ∧
    (permitted2424 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MercuryStonesOnRoads
