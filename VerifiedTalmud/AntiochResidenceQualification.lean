import VerifiedTalmud.Catalog
/-! 44b:5–7. Use an optional explicit destination. True means Antioch and false Lod. With no further specification the resolution distinguishes a house in the land from temporary lodging. Compare the inferred outcome under Rabban Shimon ben Gamliel’s distinction with each specified destination. -/
namespace Talmud.AntiochResidenceQualification
open Catalog

def paragraph5 : List String := ["או", "לחוצה", "לארץ:", "תנו", "רבנן", "המוכר", "עבדו", "לחוצה", "לארץ", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "שני", "רבן", "שמעון", "בן", "גמליאל", "אומר", "פעמי'", "יצא", "ופעמים", "לא", "יצא", "כיצד", "אמר", "פלוני", "עבדי", "מכרתיהו", "לפלוני", "אנטוכי", "לא", "יצא", "לאנטוכי", "שבאנטוכיא", "יצא"]
def paragraph6 : List String := ["והא", "תניא", "מכרתיהו", "לאנטוכי", "יצא", "לאנטוכי", "השרוי", "בלוד", "לא", "יצא"]
def paragraph7 : List String := ["לא", "קשיא", "הא", "דאית", "ליה", "ביתא", "בארץ", "ישראל", "הא", "דאית", "ליה", "אושפיזא", "בארץ", "ישראל"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev released (destination : Option Bool) (localHouse : Bool) := destination.getD (!localHouse)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 17).take 1 = ["שמעון"]) else
  false

theorem textualCase (specified abroad : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 35).take 3 = ["לאנטוכי", "שבאנטוכיא", "יצא"] ∧
     (words.drop 43).take 5 = ["לאנטוכי", "השרוי", "בלוד", "לא", "יצא"]) ∧
    (released (if specified then some abroad else none) true ≠ released (if specified then some abroad else none) false ↔ specified = false) := by
  refine ⟨by decide, ?_⟩
  cases specified <;> cases abroad <;> decide

theorem consequence (home abroad : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 50).take 12 = ["הא", "דאית", "ליה", "ביתא", "בארץ", "ישראל", "הא", "דאית", "ליה", "אושפיזא", "בארץ", "ישראל"]) ∧
    (released none home = released (some abroad) home ↔ home ≠ abroad) := by
  refine ⟨by decide, ?_⟩
  cases home <;> cases abroad <;> decide

end Talmud.AntiochResidenceQualification
