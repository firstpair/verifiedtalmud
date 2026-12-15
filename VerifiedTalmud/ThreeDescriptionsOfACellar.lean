import VerifiedTalmud.Catalog
import VerifiedTalmud.RavZevidOnTheWineCellar
/-! 95a:9. Use the initial baraita alone. Rank good wine above shop wine above vinegar. Fix the demonstrative and vary whether wine was expressly promised. -/
namespace Talmud.ThreeDescriptionsOfACellar
open Catalog

def words : List String := ["אי", "דאמר", "ליה", "מרתף", "זה", "קשיא", "דתניא", "מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה", "מרתף", "זה", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "הנמכר", "בחנות", "מרתף", "זה", "אני", "מוכר", "לך", "אפילו", "כולו", "חומץ", "הגיעו"]

abbrev minimumGrade (specified wine : Bool) : Nat := if specified then (if wine then 1 else 0) else 2

abbrev parallelWords := (words.drop 7).take 21

theorem textualCase  :
    ((words.drop 7).take 11 = ["מרתף", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "שכולו", "יפה"] ∧
     (words.drop 18).take 12 = ["מרתף", "זה", "של", "יין", "אני", "מוכר", "לך", "נותן", "לו", "יין", "הנמכר", "בחנות"] ∧
     parallelWords = ((Talmud.RavZevidOnTheWineCellar.words).drop 7).take 21) ∧
    (minimumGrade false true > minimumGrade true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 30).take 9 = ["מרתף", "זה", "אני", "מוכר", "לך", "אפילו", "כולו", "חומץ", "הגיעו"]) ∧
    (minimumGrade true w = 0 ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreeDescriptionsOfACellar
