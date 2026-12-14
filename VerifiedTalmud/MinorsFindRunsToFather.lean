import VerifiedTalmud.Catalog
/-! 12a:6–7. The flags mark a minor son or daughter and a Canaanite slave or maidservant. Adult children and Hebrew slaves keep their finds. The flags mark the child running with the find to his father and keeping it for himself. The child does the first and not the second. -/
namespace Talmud.MinorsFindRunsToFather
open Catalog

def paragraph6 : List String := ["מתני׳", "מציאת", "בנו", "ובתו", "הקטנים", "מציאת", "עבדו", "ושפחתו", "הכנענים", "מציאת", "אשתו", "הרי", "אלו", "שלו", "מציאת", "בנו", "ובתו", "הגדולים", "מציאת", "עבדו", "ושפחתו", "העברים", "מציאת", "אשתו", "שגירשה", "אע\"פ", "שלא", "נתן", "כתובה", "הרי", "אלו", "שלהן:"]
def paragraph7 : List String := ["גמ׳", "אמר", "שמואל", "מפני", "מה", "אמרו", "מציאת", "קטן", "לאביו", "שבשעה", "שמוצאה", "מריצה", "אצל", "אביו", "ואינו", "מאחר", "בידו"]

def words : List String := paragraph6 ++ paragraph7
abbrev findsForHead (minorChild canaaniteSlave : Bool) := minorChild || canaaniteSlave
abbrev shmuelReason (runsToFather keepsIt : Bool) := runsToFather && !keepsIt

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 3 = ["אמר", "שמואל", "מפני"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 8 = ["מציאת", "בנו", "ובתו", "הקטנים", "מציאת", "עבדו", "ושפחתו", "הכנענים"]) ∧
    (findsForHead m c = false ↔ m = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (r k : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 8 = ["שבשעה", "שמוצאה", "מריצה", "אצל", "אביו", "ואינו", "מאחר", "בידו"]) ∧
    (shmuelReason r k = true ↔ r = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

end Talmud.MinorsFindRunsToFather
