import VerifiedTalmud.Catalog
/-! 36a:8–9. The first flag marks Ulla’s extension to anything that might spoil; on it the bricks’ fitness does not matter. Without Ulla’s extension, only an item fit for use on the Festival may be covered. -/
namespace Talmud.CoveringBricksAgainstTheRain
open Catalog

def paragraph8 : List String := ["ומכסין", "את", "הפירות:", "אמר", "עולא", "ואפילו", "אוירא", "דלבני", "ר'", "יצחק", "אמר", "פירות", "הראוין", "ואזדא", "ר'", "יצחק", "לטעמיה", "דאמר", "ר'", "יצחק", "אין", "כלי", "ניטל", "אלא", "לדבר", "הניטל", "בשבת"]
def paragraph9 : List String := ["תנן", "מכסין", "את", "הפירות", "בכלים", "פירות", "אין", "אוירא", "דלבני", "לא", "הוא", "הדין", "דאפי'", "אוירא", "דלבני", "ואיידי", "דתנא", "רישא", "משילין", "פירות", "תנא", "סיפא", "נמי", "מכסין", "את", "הפירות"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayCover (evenUnusable fitOnFestival : Bool) := evenUnusable || fitOnFestival

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 9).take 2 = ["יצחק", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 5).take 3 = ["ואפילו", "אוירא", "דלבני"]) ∧
    (mayCover true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 32).take 5 = ["פירות", "אין", "אוירא", "דלבני", "לא"]) ∧
    (mayCover false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CoveringBricksAgainstTheRain
