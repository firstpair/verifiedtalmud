import VerifiedTalmud.Catalog
/-! 72b:2. A true flag means the whole act of slaughter belongs to the thief’s liability. Rav Aḥa son of Rava proposed liability for that small part. Rav Ashi rejects it. -/
namespace Talmud.WholeSlaughterRequired
open Catalog

def words : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "כי", "קא", "מחייב", "נמי", "אההוא", "פורתא", "א\"ל", "רב", "אשי", "לא", "תידחיה", "וטבחו", "כולו", "בעינן", "וליכא"]

abbrev liable (whole : Bool) := whole

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 2).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 4 = ["וטבחו", "כולו", "בעינן", "וליכא"]) ∧
    (liable w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 6 = ["כי", "קא", "מחייב", "נמי", "אההוא", "פורתא"]) ∧
    (liable false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WholeSlaughterRequired
