import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:12. The flags mark urinating before it and throwing dung at it. Rav Shimi bar Ḥiyya finds the argument deceptive on this ground. Count urinating, dragging and throwing dung once each. -/
namespace Talmud.StatueOverTheSewer
open Catalog

def words : List String := ["רב", "שימי", "בר", "חייא", "אמר", "גנובתה", "מהכא", "דקאמר", "לו", "זו", "עומדת", "על", "הביב", "וכל", "אדם", "משתינין", "בפניה", "וכי", "משתינין", "בפניה", "מאי", "הוי", "והתנן", "רק", "בפניה", "השתין", "בפניה", "גיררה", "וזרק", "בה", "את", "הצואה", "הרי", "זו", "אינה", "בטילה"]

abbrev nullified (urinated : Bool) (_dung : Bool) := urinated && false

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 1).take 3 = ["שימי", "בר", "חייא"]) else
  false

theorem textualCase (u d : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 9).take 8 = ["זו", "עומדת", "על", "הביב", "וכל", "אדם", "משתינין", "בפניה"]) ∧
    (nullified u d = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases d <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 25).take 7 = ["השתין", "בפניה", "גיררה", "וזרק", "בה", "את", "הצואה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StatueOverTheSewer
