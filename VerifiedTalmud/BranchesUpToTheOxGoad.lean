import VerifiedTalmud.Catalog
/-! 82b:7–8. The first flag marks a tree leaning into another’s field, the second branches lower than an ox-goad held over the plow. Those branches may be cut. The first flag marks a purchase of three trees, the second ground within the reach of a picker with his basket. He acquires the ground beneath, between and around them to that extent. -/
namespace Talmud.BranchesUpToTheOxGoad
open Catalog

def paragraph7 : List String := ["מי", "לא", "מודי", "ר'", "עקיבא", "באילן", "הנוטה", "לתוך", "שדה", "חבירו", "שקוצץ", "מלא", "מרדע", "מעל", "גבי", "מחרישה"]
def paragraph8 : List String := ["תניא", "כוותיה", "דר'", "חייא", "בר", "אבא", "הרי", "זה", "קנה", "תחתיהן", "וביניהן", "וחוצה", "להן", "כמלוא", "אורה", "וסלו"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayCut (leansOver belowGoadHeight : Bool) : Bool := leansOver && belowGoadHeight
abbrev acquiresGround (threeTrees withinPickerReach : Bool) : Bool := threeTrees && withinPickerReach

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 19).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 10).take 6 = ["שקוצץ", "מלא", "מרדע", "מעל", "גבי", "מחרישה"]) ∧
    (mayCut true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 22).take 10 = ["הרי", "זה", "קנה", "תחתיהן", "וביניהן", "וחוצה", "להן", "כמלוא", "אורה", "וסלו"]) ∧
    (acquiresGround true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BranchesUpToTheOxGoad
